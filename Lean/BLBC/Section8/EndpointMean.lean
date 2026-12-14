import BLBC.Section8.Scale

/-!
# Integrating out velocities in the mean pair measure
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Second ProbabilityTheory

def intensityScale (ξ : Measure ℝ) := ENNReal.ofReal (detA ξ)⁻¹

def positionsOf (d : PairData) : Pt := (clip d.2.1.1,clip d.2.2.1)
def abscissasOf (z : View) : Pt := (z.2.2.1.1,z.2.2.2.1)

lemma positionsOf_meas : Measurable positionsOf :=
  (clip.continuous.measurable.comp measurable_snd.fst.fst).prodMk
    (clip.continuous.measurable.comp measurable_snd.snd.fst)

lemma abscissasOf_meas : Measurable abscissasOf := by unfold abscissasOf; fun_prop

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {Q : Set Pt} {m : ProbabilityMeasure Pt}
  {π : ProbabilityMeasure Process}

lemma mean_positions (hξ : ∀ᵐ x ∂ξ, x ∈ Set.Icc (0:ℝ) 1)
    (κ : VelocityKernel) [IsMarkovKernel κ] {g : Pt → ℝ≥0∞} (hg : Measurable g) (q : Pt) :
    mean ξ κ (g ∘ positionsOf) q = ∫⁻ x, g x ∂gapProduct ξ (intensityScale ξ) := by
  rw [mean_eq κ q (hg.comp positionsOf_meas),gapProduct,
    lintegral_withDensity_eq_lintegral_mul _ positiveGap_meas hg,
    lintegral_smul_measure,smul_eq_mul,← lintegral_const_mul _ (positiveGap_meas.mul hg)]
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hξ,
    Measure.quasiMeasurePreserving_snd.ae hξ] with x h₁ h₂
  have he : conditional ξ κ (g ∘ positionsOf) q x = g x := by
    simp [conditional,positionsOf,weave,clip_eq h₁,clip_eq h₂]
  rw [he,Second.jac,div_eq_mul_inv,mul_comm (x.2-x.1),ENNReal.ofReal_mul (inv_nonneg.mpr (det_pos hξ).le),
    mul_assoc]
  rfl

lemma position_lintegral (hm : (m : Measure Pt) = centers Q) (hQ : MeasurableSet Q)
    (hξ : ∀ᵐ x ∂ξ, x ∈ Set.Icc (0:ℝ) 1) (ha : average π = target Q (pairLaw ξ κ))
    {g : Pt → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g (abscissasOf z) ∂average π) =
      ∫⁻ x, g x ∂gapProduct ξ (intensityScale ξ) := by
  have he (d : PairData) : (∫⁻ z, (g ∘ abscissasOf) (assemble (d,z)) ∂(uniform : Measure Pt)) =
      (g ∘ positionsOf) d := by
    change (∫⁻ _z, (g ∘ positionsOf) d ∂(uniform : Measure Pt)) = _
    simp
  change (∫⁻ z, (g ∘ abscissasOf) z ∂average π) = _
  rw [ha,target_integral (hg.comp abscissasOf_meas)]
  simp_rw [he]
  rw [mean_over (hg.comp positionsOf_meas) hQ,← hm]
  simp_rw [mean_positions hξ κ hg]
  simp

end
end BLBC.Sweep.Local

