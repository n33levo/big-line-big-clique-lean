import BLBC.Section8.Bands

/-!
# Sums in integer squares and their integrals on invariant events
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


def region (a R : ℕ) : Set Pt :=
  Set.Ico (a:ℝ) (a+R:ℝ) ×ˢ Set.Ico (a:ℝ) (a+R:ℝ)

def sites (a R : ℕ) : Finset Grid :=
  Finset.Ico (a:ℤ) (a+R:ℤ) ×ˢ Finset.Ico (a:ℤ) (a+R:ℤ)

lemma grid_region (a R : ℕ) (x : Pt) : grid x ∈ sites a R ↔ x ∈ region a R := by
  simp [sites,region,grid,Int.le_floor,Int.floor_lt]

lemma sites_card (a R : ℕ) : (sites a R).card = R^2 := by
  simp [sites,Int.card_Ico,sq]

lemma region_meas (a R : ℕ) : MeasurableSet (region a R) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma region_volume (a R : ℕ) : volume (region a R) = (R:ℝ≥0∞)^2 := by
  simp [region,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,sq]

lemma enlarge {x y : Pt} {K R : ℕ} (hx : x ∈ region K R) (h : dist x y < (K:ℝ)) :
    y ∈ region 0 (R+2*K) := by
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_lt,abs_lt] at h
  simp only [region,Set.mem_prod,Set.mem_Ico,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_zero] at hx ⊢
  constructor <;> constructor <;> linarith

def readBlock (a R : ℕ) (f : C(Details,ℝ)) (ω : Process) :=
  ∑ h ∈ sites a R, readCell f (shift h ω)

variable {π : ProbabilityMeasure Process}
  (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))

lemma readBlock_meas (a R : ℕ) (f : C(Details,ℝ)) : Measurable (readBlock a R f) :=
  Finset.measurable_fun_sum _ (fun h _ =>
    (readCell_meas f.continuous.measurable).comp (shift_cont h).measurable)

lemma readBlock_cont {ω : Process} (hw : finiteLists ω) (a R : ℕ) (f : C(Details,ℝ)) :
    ContinuousAt (readBlock a R f) ω := by
  refine tendsto_finsetSum (f := fun h y => readCell f (shift h y)) (a := fun h =>
    readCell f (shift h ω)) (sites a R) (fun h _ => ?_)
  change ContinuousAt (fun y => readCell f (shift h y)) ω
  have hs := (stops_open h _).eventually_mem ((stops_iff ω h _).mpr ⟨hw _,rfl⟩)
  apply (continuous_finsetSum (Finset.range (size ω h))
    (fun k _ => f.continuous.comp (atSlot_cont h k).snd)).continuousAt.congr
  filter_upwards [hs] with y hy
  simp only [readCell,size_shift,detail_shift,Function.comp_apply,((stops_iff _ _ _).mp hy).2]

include ht in
lemma readBlock_int [IsFiniteMeasure (average π)] (a R : ℕ) (f : C(Details,ℝ)) :
    Integrable (readBlock a R f) (π : Measure Process) :=
  integrable_finsetSum _ fun h _ =>
    (ht h).integrable_comp_of_integrable (readCell_int (population_int (π := π)) f)

include ht in
lemma readBlock_integral [IsFiniteMeasure (average π)] {S : Set Process}
    (hs : MeasurableSet[Spatial.invariant shift] S) (a R : ℕ) (f : C(Details,ℝ)) :
    (∫ ω in S, readBlock a R f ω ∂(π : Measure Process)) =
      (R:ℝ)^2 * ∫ ω in S, readCell f ω ∂(π : Measure Process) := by
  have hi := readCell_int (population_int (π := π)) f
  have hm := Spatial.invariant_le shift _ hs
  have he (h : Grid) : (∫ ω in S, readCell f (shift h ω) ∂(π : Measure Process)) =
      ∫ ω in S, readCell f ω ∂(π : Measure Process) := by
    rw [← integral_indicator hm,← integral_indicator hm]
    have e : (S.indicator (readCell f)) ∘ shift h = S.indicator (fun ω => readCell f (shift h ω)) := by
      funext x
      simp only [Function.comp_apply,← Set.indicator_comp_right,Spatial.invariant_set hs]
      rfl
    rw [← e]
    have hg := integral_map (μ := (π : Measure Process)) (ht h).measurable.aemeasurable
      ((readCell_meas f.continuous.measurable).indicator hm).aestronglyMeasurable
    rw [(ht h).map_eq] at hg
    exact hg.symm
  unfold readBlock
  rw [integral_finsetSum (f := fun h x => readCell f (shift h x)) _ (fun h _ => ((ht h).integrable_comp_of_integrable hi).restrict)]
  simp only [he,sum_const,nsmul_eq_mul,sites_card,Nat.cast_pow]

lemma readBlock_raw {P : Finset Pt} (hs : ∀ x ∈ P, x ∈ square) (D : SimpleGraph Pt)
    (v : Pt → Pt) (q : Pt) (a R : ℕ) (f : C(Details,ℝ)) :
    readBlock a R f (raw P D v q) =
      ∑ i ∈ pairs P, (region a R).indicator
        (fun _ => f (physical P D v q i).2) (site P q i) := by
  have he (h : Grid) : readCell f (shift h (raw P D v q)) =
      ∑ i ∈ cluster P h q, f (physical P D v q i).2 := by
    simp only [readCell,size_shift,detail_shift]
    exact cell_sum hs D v q h (fun z => f z.2)
  have hcl (h : Grid) : cluster P h q = (pairs P).filter (fun i => grid (site P q i) = h) :=
    by ext; rw [cluster_iff,mem_filter]
  simp only [readBlock,he,hcl,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : grid (site P q i) ∈ sites a R
  · rw [sum_eq_single_of_mem _ h,Set.indicator_of_mem ((grid_region _ _ _).mp h)]
    · exact ite_eq_left rfl
    exact fun _ _ hn => ite_eq_right (Ne.symm hn)
  · rw [Set.indicator_of_notMem (mt (grid_region _ _ _).mpr h)]
    exact Finset.sum_eq_zero fun g hg => ite_eq_right (fun e : grid (site P q i) = g => h (e.symm ▸ hg))

end
end BLBC.Sweep.Local

