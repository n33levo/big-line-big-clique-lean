import BLBC.Section9.Samples

/-!
# Every neighborhood of a supported mark occurs on either side
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

variable {ω : Process} {φ : ℕ → ℕ} {ν : Measure Details} [IsFiniteMeasure ν]
  {E : Set Pt} {V : Set Details} {d : Details}

lemma scaled_hit (hE : IsOpen E) (hV : IsOpen V) (R : ℕ)
    (h : scaled ω R (E ×ˢ V) ≠ 0) :
    ∃ h k, ω ∈ occupied h k ∧ (R:ℝ)⁻¹ • (atSlot ω h k).1 ∈ E ∧ (atSlot ω h k).2 ∈ V := by
  have hm := hE.measurableSet.prod hV.measurableSet
  by_contra hn
  apply h
  rw [scaled,smul_apply,smul_eq_mul,Measure.map_apply (shrink_cont R).measurable hm,counting,
    Measure.sum_apply_of_countable]
  refine mul_eq_zero_of_right _ ?_
  apply tsum_eq_zero_iff.mpr
  intro a
  rw [Measure.sum_apply_of_countable]
  apply tsum_eq_zero_iff.mpr
  intro k
  by_cases ho : ω ∈ occupied a k
  · have h' : atSlot ω a k ∉ shrink R ⁻¹' (E ×ˢ V) :=
      fun he => hn ⟨a,k,ho,he⟩
    rw [contribution,ite_eq_left ho,Measure.dirac_apply' _ ((shrink_cont R).measurable hm),
      indicator_of_notMem h']
  · rw [contribution,ite_eq_right ho]
    rfl

theorem sample_hit (ha : OnPlane ω φ ν) (hE : IsOpen E) (hne : E.Nonempty)
    (hV : IsOpen V) (hd : d ∈ V) (hs : d ∈ ν.support) :
    ∀ᶠ j in atTop, ∃ h k, ω ∈ occupied h k ∧
      ((φ j).factorial:ℝ)⁻¹ • (atSlot ω h k).1 ∈ E ∧ (atSlot ω h k).2 ∈ V := by
  obtain ⟨f,hf,hf',hp⟩ := spatial_bump hE hne
  obtain ⟨g,_,hg,hq⟩ := support_bump hV hd hs
  filter_upwards [(sample_limit ha hf g).eventually_const_lt (mul_pos hp hq)] with j hj
  apply scaled_hit hE hV
  intro he
  have hz : productTest f g =ᵐ[scaled ω (φ j).factorial] 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp he] with z h
    by_contra hn
    exact h ⟨hf' (subset_tsupport _ (left_ne_zero_of_mul hn)),
      hg (subset_tsupport _ (right_ne_zero_of_mul hn))⟩
  rw [integral_congr_ae hz] at hj
  simp only [Pi.zero_apply,integral_zero] at hj
  exact lt_irrefl _ hj

end
end BLBC.Sweep.Layers

