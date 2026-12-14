import BLBC.Section4.Measures
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The limit of the rank marginal

Partition the unit square by the two ranks. Rounding both coordinates up
to the right edge of their cells preserves equality on the diagonal.
This gives pointwise convergence of the ordered tests, even there.
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology BoundedContinuousFunction Finset Classical
open scoped ENNReal NNReal
noncomputable section

def unitSquare : Set Pt := Set.Ico 0 1 ×ˢ Set.Ico 0 1
def triangle : Set Pt := {p : Pt | p.1 < p.2} ∩ (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)
def ranks (x : PairMark) : Pt := x.2
def strip (P : Finset Pt) (i : Pt) : Set ℝ :=
  Set.Ico ((rank P (axis P) i : ℝ) / P.card) (R P i)
def rect (P : Finset Pt) (p : Pt × Pt) : Set Pt := strip P p.1 ×ˢ strip P p.2

def roundUp (n : ℕ) (x : ℝ) : ℝ := ((⌊x * n⌋₊:ℝ) + 1) / n
def rounded (n : ℕ) (x : Pt) : Pt := (roundUp n x.1,roundUp n x.2)
def ordered (f : Pt → ℝ) (x : Pt) : ℝ := if x.1 < x.2 then f x else 0

variable {P : Finset Pt} {i j : Pt} {x : ℝ}

lemma strip_floor (hn : 0 < P.card) :
    x ∈ strip P i ↔ 0 ≤ x ∧ ⌊x * P.card⌋₊ = rank P (axis P) i := by
  have hp : 0 < (P.card:ℝ) := by positivity
  rw [strip,Set.mem_Ico,R,div_le_iff₀ hp,lt_div_iff₀ hp]
  constructor
  · intro h
    have hz := (Nat.cast_nonneg _).trans h.1
    exact ⟨nonneg_of_mul_nonneg_left hz hp,(Nat.floor_eq_iff hz).mpr h⟩
  · rintro ⟨hx,h⟩
    exact (Nat.floor_eq_iff (mul_nonneg hx hp.le)).mp h

lemma exists_strip (hn : 0 < P.card) (hx : x ∈ Set.Ico (0:ℝ) 1) :
    ∃ i ∈ P, x ∈ strip P i := by
  have hp : 0 < (P.card:ℝ) := by positivity
  have h : ⌊x * P.card⌋₊ < P.card :=
    (Nat.floor_lt (mul_nonneg hx.1 hp.le)).mpr (by nlinarith [hx.2])
  obtain ⟨i,hi,he⟩ := exists_rank (s := axis P) h
  exact ⟨i,hi,(strip_floor hn).mpr ⟨hx.1,he.symm⟩⟩

lemma strip_subset (hi : i ∈ P) : strip P i ⊆ Set.Ico (0:ℝ) 1 :=
  fun _ hx => ⟨(div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hx.1,
    hx.2.trans_le (R_le hi)⟩

lemma strip_unique (hi : i ∈ P) (hj : j ∈ P) (h : x ∈ strip P i) (h' : x ∈ strip P j) :
    i = j := by
  have hn := card_pos.mpr ⟨i,hi⟩
  exact rank_injOn hi hj (((strip_floor hn).mp h).2.symm.trans ((strip_floor hn).mp h').2)

lemma roundUp_strip (hn : 0 < P.card) (hx : x ∈ strip P i) : roundUp P.card x = R P i := by
  rw [roundUp,((strip_floor hn).mp hx).2,R]

lemma rect_union (hn : 0 < P.card) :
    (⋃ p ∈ P ×ˢ P, rect P p) = unitSquare := by
  ext z
  simp only [Set.mem_iUnion,rect,unitSquare,Set.mem_prod]
  constructor
  · rintro ⟨p,hp,hx,hy⟩
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    exact ⟨strip_subset hi hx,strip_subset hj hy⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨i,hi,hi'⟩ := exists_strip hn hx
    obtain ⟨j,hj,hj'⟩ := exists_strip hn hy
    exact ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,hi',hj'⟩

lemma rect_volume (P : Finset Pt) (p : Pt × Pt) :
    volume.real (rect P p) = 1 / (P.card:ℝ)^2 := by
  have h (i : Pt) : volume.real (strip P i) = 1 / (P.card:ℝ) := by
    rw [strip,R,Real.volume_real_Ico,← sub_div,add_sub_cancel_left,max_eq_left (by positivity)]
  rw [Measure.real_def,rect,Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul,
    ← Measure.real_def,← Measure.real_def,h,h,sq,div_mul_div_comm,one_mul]

lemma square_finite : volume unitSquare ≠ ∞ := by
  simp [unitSquare,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico]

lemma square_measurable : MeasurableSet unitSquare :=
  measurableSet_Ico.prod measurableSet_Ico

lemma rect_sum (hn : 0 < P.card) (g : Pt → ℝ) :
    (∫ x in unitSquare, g (rounded P.card x)) =
      (∑ p ∈ P ×ˢ P, g (R P p.1,R P p.2)) / (P.card:ℝ)^2 := by
  have hs (p : Pt × Pt) : MeasurableSet (rect P p) := measurableSet_Ico.prod measurableSet_Ico
  have he (p : Pt × Pt) : Set.EqOn (fun x => g (rounded P.card x))
      (fun _ => g (R P p.1,R P p.2)) (rect P p) := by
    intro x hx
    simp only [rounded,roundUp_strip hn hx.1,roundUp_strip hn hx.2]
  have hi (p : Pt × Pt) (hp : p ∈ P ×ˢ P) :
      IntegrableOn (fun x => g (rounded P.card x)) (rect P p) volume := by
    apply IntegrableOn.congr_fun _ (he p).symm (hs p)
    refine integrableOn_const ?_
    exact ((measure_mono (Set.subset_iUnion₂_of_subset p hp (Set.Subset.refl (rect P p)))).trans_lt
      (show volume (⋃ p ∈ P ×ˢ P, rect P p) < ∞ by rw [rect_union hn]; exact square_finite.lt_top)).ne
  rw [← rect_union hn,integral_biUnion_finset _ (fun p _ => hs p) _ hi,Finset.sum_div]
  · apply sum_congr rfl
    intro p _
    rw [setIntegral_congr_fun (hs p) (he p),setIntegral_const,rect_volume,smul_eq_mul]
    ring
  · intro p hp q hq hne
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    obtain ⟨h₃,h₄⟩ := mem_product.mp hq
    exact Set.disjoint_left.mpr fun x hx hy => hne (Prod.ext
      (strip_unique h₁ h₃ hx.1 hy.1) (strip_unique h₂ h₄ hx.2 hy.2))

lemma integral_rank (hn : 0 < P.card) (g : Pt →ᵇ ℝ) :
    (∫ x, g x ∂((M P).map ranks)) = ∫ x in unitSquare, ordered g (rounded P.card x) := by
  rw [FiniteMeasure.toMeasure_map,integral_map (show Measurable ranks from measurable_snd).aemeasurable
    g.continuous.aestronglyMeasurable,M,sample_integral,pairs,sum_filter,rect_sum hn]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  simp only [ordered,ranks,pairMark,R_strict_iff hi hj]


lemma rounded_measurable (n : ℕ) : Measurable (rounded n) := by
  have h : Measurable (roundUp n) := by
    unfold roundUp
    fun_prop
  exact (h.comp measurable_fst).prodMk (h.comp measurable_snd)

lemma roundUp_limit (hx : 0 ≤ x) : Tendsto (fun n => roundUp n x) atTop (𝓝 x) := by
  have h := ((tendsto_nat_floor_mul_div_atTop (a := x) hx).comp
    tendsto_natCast_atTop_atTop).add tendsto_one_div_atTop_nhds_zero_nat
  simpa only [Function.comp_def,add_zero,roundUp,add_div] using h

lemma ordered_limit (x : Pt) (hx : x ∈ unitSquare) (g : Pt →ᵇ ℝ) :
    Tendsto (fun n => ordered g (rounded n x)) atTop (𝓝 (ordered g x)) := by
  have h₁ := roundUp_limit hx.1.1
  have h₂ := roundUp_limit hx.2.1
  rcases lt_trichotomy x.1 x.2 with h|h|h
  · have hlim : Tendsto (fun n => rounded n x) atTop (𝓝 x) := h₁.prodMk_nhds h₂
    rw [ordered,ite_eq_left h]
    apply (g.continuous.continuousAt.tendsto.comp hlim).congr'
    filter_upwards [h₁.eventually_lt h₂ h] with n hn
    exact (ite_eq_left hn).symm
  · simp [ordered,rounded,h]
  · rw [ordered,ite_eq_right h.not_gt]
    apply tendsto_const_nhds.congr'
    filter_upwards [h₂.eventually_lt h₁ h] with n hn
    exact (ite_eq_right hn.not_gt).symm

lemma triangle_measurable : MeasurableSet triangle :=
  (measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_Ioo.prod measurableSet_Ioo)

lemma triangle_finite : volume triangle ≠ ∞ := by
  have hst : triangle ⊆ unitSquare := fun _ h =>
    ⟨⟨h.2.1.1.le,h.2.1.2⟩,h.2.2.1.le,h.2.2.2⟩
  exact ((measure_mono hst).trans_lt square_finite.lt_top).ne

lemma square_limit (g : Pt →ᵇ ℝ) :
    Tendsto (fun n => ∫ x in unitSquare, ordered g (rounded n x)) atTop
      (𝓝 (∫ x in triangle, g x)) := by
  have he : (∫ x in unitSquare, ordered g x) = ∫ x in triangle, g x := by
    have hmeas : MeasurableSet {p : Pt | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
    have heq : (volume : Measure Pt).restrict unitSquare =
        volume.restrict (Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (0:ℝ) 1) := by
      rw [Measure.volume_eq_prod]
      exact Measure.restrict_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Ico.symm Ioo_ae_eq_Ico.symm)
    change (∫ x in unitSquare, Set.indicator {p : Pt | p.1 < p.2} (⇑g) x) = _
    rw [heq,integral_indicator hmeas,Measure.restrict_restrict hmeas,triangle]
  rw [← he]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
  · intro n
    have h : Measurable (ordered g) := g.continuous.measurable.indicator
      (measurableSet_lt measurable_fst measurable_snd)
    exact (h.comp (rounded_measurable n)).aestronglyMeasurable
  · exact integrableOn_const square_finite
  · intro n
    filter_upwards with x
    unfold ordered
    split
    · exact norm_coe_le_norm _ _
    · simp
  · filter_upwards [ae_restrict_mem square_measurable] with x hx
    exact ordered_limit x hx g

/-- Exact Lebesgue marginal on the open ordered triangle. -/
theorem rank_marginal {A : ℕ → Finset Pt} (hn : Tendsto (fun n => (A n).card) atTop atTop)
    {μ : FiniteMeasure PairMark} (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 μ)) :
    (μ.map ranks : Measure Pt) = volume.restrict triangle := by
  let ν : FiniteMeasure Pt := ⟨volume.restrict triangle, by
    constructor
    simpa using triangle_finite.lt_top⟩
  suffices μ.map ranks = ν by rw [this]; rfl
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro g
  have h := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
    (show Continuous ranks from continuous_snd)
  refine tendsto_nhds_unique (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h g) ?_
  apply ((square_limit g).comp hn).congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n hl
  exact (integral_rank hl g).symm

lemma ordered_ae {μ : FiniteMeasure PairMark}
    (hr : (μ.map ranks : Measure Pt) = volume.restrict triangle) :
    ∀ᵐ p ∂(μ : Measure PairMark), 0 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < 1 := by
  have h : ∀ᵐ p ∂(μ.map ranks : Measure Pt), p ∈ triangle := by
    rw [hr]
    exact ae_restrict_mem triangle_measurable
  filter_upwards [ae_of_ae_map (show Measurable ranks from measurable_snd).aemeasurable h] with p hp
  exact ⟨hp.2.1.1,hp.1,hp.2.2.2⟩

/-- Even in the weak limit a chosen blocker is strictly between its two endpoints. -/
theorem strict_ae {μ : FiniteMeasure PairMark} {τ : FiniteMeasure TripleMark} {L : ℕ}
    (hr : (μ.map ranks : Measure Pt) = volume.restrict triangle)
    (h : ∀ b, (τ.map (adj b) : Measure PairMark) ≤ (L:ℝ≥0) • (μ : Measure PairMark)) :
    ∀ᵐ p ∂(τ : Measure TripleMark), 0 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧
      p.2.2.1 < p.2.2.2 ∧ p.2.2.2 < 1 := by
  have ha (b : Bool) : (τ.map (adj b) : Measure PairMark) ≪ (μ : Measure PairMark) :=
    Measure.absolutelyContinuous_of_le_smul (c := (L:ℝ≥0)) (h b)
  have hb (b : Bool) := ae_of_ae_map (adj_continuous b).measurable.aemeasurable
    ((ha b).ae_le (ordered_ae hr))
  filter_upwards [hb true,hb false] with p hx hy
  exact ⟨hx.1,hx.2.1,hy.2.1,hy.2.2⟩

end
end BLBC.Sweep
