import BLBC.Section8.Lemma82

/-!
# Multiplicities of the adjacent pairs of a hidden pair

The original pair and both pairs involving its blocker have the
same strict-prefix site. Hence their three cell indices agree even
on boundaries.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


open BoundedContinuousFunction

def tripleAbscissas (z : Details) : Triple := (z.1.1,z.2.2.2.1,z.2.1.1)
def branch (b : Bool) := if b then leftRanks else rightRanks
def tripleCount (ν : Measure Details) := (ν.restrict markedHidden).map tripleAbscissas

lemma tripleAbscissas_cont : Continuous tripleAbscissas := by unfold tripleAbscissas; fun_prop
lemma branch_cont (b : Bool) : Continuous (branch b) := by
  cases b
  · change Continuous rightRanks
    unfold rightRanks
    fun_prop
  · change Continuous leftRanks
    unfold leftRanks
    fun_prop

instance tripleCount_finite (ν : Measure Details) [IsFiniteMeasure ν] :
    IsFiniteMeasure (tripleCount ν) := by unfold tripleCount; infer_instance

lemma triple_outer (ν : Measure Details) :
    (tripleCount ν).map outerRanks = hiddenCount ν := by
  rw [tripleCount,Measure.map_map outer_meas tripleAbscissas_cont.measurable]
  rfl

lemma hidden_le (ν : Measure Details) : hiddenCount ν ≤ pairCount ν := by
  apply Measure.le_iff.mpr
  intro S hs
  rw [hiddenCount,pairCount,Measure.map_apply pairAbscissas_cont.measurable hs,
    Measure.map_apply pairAbscissas_cont.measurable hs]
  exact Measure.restrict_le_self _

def sideTest (b : Bool) (g : Pt →ᵇ ℝ) : C(Details,ℝ) :=
  ⟨markedHidden.indicator (fun z => g (branch b (tripleAbscissas z))),by
    have h : IsClopen markedHidden :=
      ⟨(isClosed_discrete {true}).preimage flags_cont,(isOpen_discrete {true}).preimage flags_cont⟩
    exact h.continuous_indicator (g.continuous.comp ((branch_cont b).comp tripleAbscissas_cont))⟩

def mainTest (g : Pt →ᵇ ℝ) : C(Details,ℝ) :=
  ⟨g ∘ pairAbscissas,g.continuous.comp pairAbscissas_cont⟩

variable {P : Finset Pt} {D : SimpleGraph Pt} {v : Pt → Pt} {q : Pt} {h : Grid}
  {L : ℕ} {l : Index}

lemma readCell_raw (hs : ∀ x ∈ P, x ∈ square) (D : SimpleGraph Pt) (v : Pt → Pt)
    (q : Pt) (f : C(Details,ℝ)) :
    readCell f (raw P D v q) = ∑ i ∈ cluster P 0 q, f (physical P D v q i).2 :=
  cell_sum hs D v q 0 (fun z => f z.2)

lemma side_site (b : Bool) (hl : l ∈ hidden P) (q : Pt) :
    site P q (side P b l) = site P q l := by
  have h := Second.origin_blocker (mem_pairs.mp (mem_filter.mp hl).1).2.2 (middle_spec hl).2
  cases b <;> simp [site,side,h]

lemma side_cluster (b : Bool) (hl : l ∈ cluster P h q ∩ hidden P) :
    side P b l ∈ cluster P h q := by
  obtain ⟨hl,hp⟩ := Finset.mem_inter.mp hl
  exact cluster_iff.mpr ⟨side_mem b hp,(congrArg grid (side_site b hp q)).trans (cluster_iff.mp hl).2⟩

lemma side_value (b : Bool) (g : Pt →ᵇ ℝ) (l : Index) :
    sideTest b g (physical P D v q l).2 =
      if l ∈ hidden P then mainTest g (physical P D v q (side P b l)).2 else 0 := by
  by_cases he : l ∈ hidden P <;> cases b <;>
    simp [sideTest,markedHidden,Set.indicator,flags,mainTest,tripleAbscissas,branch,leftRanks,
      rightRanks,physical,side,he,pairAbscissas,xy,ends,pack]

lemma side_read (hs : ∀ x ∈ P, x ∈ square) (hL : LineBound P L) (D : SimpleGraph Pt)
    (v : Pt → Pt) (q : Pt) (b : Bool) (g : Pt →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x) :
    readCell (sideTest b g) (raw P D v q) ≤ (L:ℝ) * readCell (mainTest g) (raw P D v q) := by
  rw [readCell_raw hs,readCell_raw hs]
  simp_rw [side_value]
  let S := cluster P 0 q ∩ hidden P
  have he : (cluster P 0 q).filter (fun l => l ∈ hidden P) = S := by ext; simp [S]
  rw [← Finset.sum_filter,he]
  let F := fun j => mainTest g (physical P D v q j).2
  rw [← sum_fiberwise_of_maps_to' (s := S) (t := cluster P 0 q) (g := side P b)
    (fun _ h => side_cluster b h) F,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : (S.filter fun p => side P b p = j).card ≤ L :=
    le_trans (card_le_card (filter_subset_filter _ (Finset.inter_subset_right))) (side_card hL b j)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (hg _)

end
end BLBC.Sweep.Local

