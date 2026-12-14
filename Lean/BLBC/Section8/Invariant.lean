import BLBC.Section8.Action
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# The invariant sigma field and invariant representatives
-/
namespace BLBC.Sweep.Spatial
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 550000

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {τ : Site → Ω → Ω} (ht : ∀ g, MeasurePreserving (τ g) μ μ)
  (hz : ∀ x, τ 0 x = x) (ha : ∀ i j x, τ i (τ j x) = τ (i+j) x)

@[instance_reducible]
def invariant (τ : Site → Ω → Ω) := ⨅ i, MeasurableSpace.invariants (τ i)

lemma invariant_le (τ : Site → Ω → Ω) : invariant τ ≤ mΩ :=
  iInf_le_of_le 0 (MeasurableSpace.invariants_le _)

lemma invariant_set {S : Set Ω} (hs : MeasurableSet[invariant τ] S) (i : Site) :
    τ i ⁻¹' S = S := (MeasurableSpace.measurableSet_iInf.mp hs i).2

lemma invariant_meas {B : Type} [MeasurableSpace B] {f : Ω → B} (hm : Measurable f)
    (hf : ∀ i x, f (τ i x) = f x) : Measurable[invariant τ] f := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro i
  exact ⟨hm hS,Set.ext fun x => by simp only [Set.mem_preimage,hf]⟩

include hz ha in
lemma invariant_rep {y : Lp ℝ 1 μ} (hy : ∀ i, op ht i y = y) :
    AEStronglyMeasurable[invariant τ] y μ := by
  let A := {x : Ω | ∀ i, y (τ i x) = y x}
  have hm : MeasurableSet A := by
    have he : A = ⋂ i, {x : Ω | y (τ i x) = y x} := by ext; simp [A]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      measurableSet_eq_fun ((Lp.stronglyMeasurable y).measurable.comp (ht i).measurable)
        (Lp.stronglyMeasurable y).measurable
  have he : ∀ᵐ x ∂μ, x ∈ A := by
    apply ae_all_iff.mpr
    intro i
    have h : ⇑(op ht i y) =ᵐ[μ] (⇑y ∘ τ i) := Lp.coeFn_compMeasurePreserving y (ht i)
    rw [hy i] at h
    exact h.symm
  have hA (i : Site) (x : Ω) : τ i x ∈ A ↔ x ∈ A := by
    constructor
    · intro h j
      have h₁ := h (j-i)
      have h₂ := h (-i)
      rw [ha,sub_add_cancel] at h₁
      rw [ha,neg_add_cancel,hz] at h₂
      exact h₁.trans h₂.symm
    · intro h j
      rw [ha,h (j+i),h i]
  have hi : Measurable[invariant τ] (A.indicator (⇑y)) := by
    apply invariant_meas ((Lp.stronglyMeasurable y).measurable.indicator hm)
    intro i x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem ((hA i x).mpr hx),indicator_of_mem hx,hx i]
    · rw [indicator_of_notMem (mt (hA i x).mp hx),indicator_of_notMem hx]
  exact ⟨_,hi.stronglyMeasurable,he.mono fun x hx => (indicator_of_mem hx _).symm⟩

end
end BLBC.Sweep.Spatial

