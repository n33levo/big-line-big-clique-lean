import BLBC.Section8.Determination

/-!
# The area normalization fixes the scalar in every component
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

lemma gap_one {P : Measure Pt} (ho : ∀ᵐ p ∂P, orderedEnds p)
    (he : (∫ p, p.2 - p.1 ∂P) = 1) : (∫⁻ p, positiveGap p ∂P) = 1 := by
  have hi : Integrable (fun p : Pt => p.2-p.1) P := by
    by_contra h
    rw [integral_undef h] at he
    exact zero_ne_one he
  have hn : 0 ≤ᵐ[P] fun p => p.2 - p.1 := ho.mono fun _ h => sub_nonneg.mpr h.2.1.le
  rw [← ENNReal.ofReal_one,← he,ofReal_integral_eq_lintegral_ofReal hi hn]
  rfl

lemma scale_unique {ξ : Measure ℝ} {b c : ℝ≥0∞}
    (hb : (∫⁻ p, positiveGap p ∂gapProduct ξ b) = 1)
    (hc : (∫⁻ p, positiveGap p ∂gapProduct ξ c) = 1) : b = c := by
  let I := ∫⁻ p, positiveGap p ∂(ξ.prod ξ).withDensity positiveGap
  rw [gapProduct,withDensity_smul_measure,lintegral_smul_measure,smul_eq_mul] at hb hc
  change b * I = 1 at hb
  change c * I = 1 at hc
  calc
    b = b * (c * I) := by rw [hc,mul_one]
    _ = c * (b * I) := mul_left_comm _ _ _
    _ = c := by rw [hb,mul_one]

theorem same_product {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} [IsProbabilityMeasure π]
    {P : Ω → Measure Pt} {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    {b : ℝ≥0∞} (hp : Measurable P) (hb : b ≠ ∞)
    (he : π.bind P = gapProduct ξ b) (hf : ∀ᵐ ω ∂π, GapForm (P ω))
    (hg : ∀ᵐ ω ∂π, (∫⁻ p, positiveGap p ∂P ω) = 1) :
    ∀ᵐ ω ∂π, P ω = gapProduct ξ b := by
  have h₁ : (∫⁻ p, positiveGap p ∂gapProduct ξ b) = 1 := by
    rw [← he,Measure.lintegral_bind hp.aemeasurable positiveGap_meas.aemeasurable,
      lintegral_congr_ae (show (fun ω => ∫⁻ p, positiveGap p ∂P ω) =ᵐ[π] fun _ => 1 from hg)]
    simp
  filter_upwards [same_base hp hb he hf,hg] with ω h hω
  obtain ⟨c,hc⟩ := h
  rw [hc] at hω
  rw [hc,scale_unique hω h₁]

end
end BLBC.Sweep.Local

