import BLBC.Section6.Typical
import BLBC.Section6.Detect

/-!
# Directional derivatives and nonnegative witnesses on both sides
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology BoundedContinuousFunction Set
noncomputable section

lemma weighted_integrable {μ : Measure ℝ} (f : ℝ →ᵇ ℝ) {g : ℝ → ℝ} (hg : Integrable g μ) :
    Integrable (fun x => f x * g x) μ :=
  hg.bdd_mul f.continuous.aestronglyMeasurable (Eventually.of_forall fun x => norm_coe_le_norm f x)

lemma signed_density_integral {μ : Measure ℝ} (f : ℝ →ᵇ ℝ) {g : ℝ → ℝ}
    (hm : Measurable g) (hg : Integrable g μ) :
    (∫ᵛ x, f x ∂<•μ.withDensityᵥ g) = ∫ x, f x * g x ∂μ := by
  have h₁ := isFiniteMeasure_withDensity_ofReal hg.2
  have h₂ : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (-g x)) :=
    isFiniteMeasure_withDensity_ofReal (f := fun x => -g x) hg.neg.2
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hg,
    VectorMeasure.integral_sub_vectorMeasure (signed_integrable _ f) (signed_integrable _ f),
    VectorMeasure.integral_toSignedMeasure,VectorMeasure.integral_toSignedMeasure,
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (-g x)) hm.neg.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal',smul_eq_mul]
  have hi {u : ℝ → ℝ} (hu : Integrable u μ) : Integrable (fun x => u x * f x) μ :=
    hu.mul_bdd f.continuous.aestronglyMeasurable (Eventually.of_forall fun x => norm_coe_le_norm f x)
  rw [← integral_sub (hi hg.pos_part) (hi (u := fun x => max (-g x) 0) hg.neg.pos_part)]
  apply integral_congr_ae
  filter_upwards with x
  rcases le_total 0 (g x) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring

lemma component_integral (P : Measure Pt) {σ : SignedMeasure ℝ}
    (hv : ∀ A, rankDerivative P A = 0 → σ A = 0) (f : ℝ →ᵇ ℝ) :
    (∫ᵛ x, f x ∂<•σ) = ∫ x, f x * σ.rnDeriv (rho P) x ∂rho P := by
  have ha : σ ≪ᵥ (rho P).toENNRealVectorMeasure := by
    apply VectorMeasure.AbsolutelyContinuous.mk
    intro A ha hz
    rw [Measure.toENNRealVectorMeasure_apply_measurable ha] at hz
    exact hv _ ((VectorMeasure.variation_apply_eq_zero ha).mp hz A (Subset.refl _) ha)
  rw [← signed_density_integral f (σ.measurable_rnDeriv (rho P)) (σ.integrable_rnDeriv _),
    SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ ha]

theorem dot_integral (P : Measure Pt) (v : Pt) (f : ℝ →ᵇ ℝ) :
    dot (vectorIntegral (derivative P) f) v =
      ∫ x, f x * dot (direction P x) v ∂rho P := by
  have h := direction_integrable P
  simp only [dot,vectorIntegral]
  rw [component_integral P (σ := (derivative P).1) (fun _ h => congrArg Prod.fst h),
    component_integral P (σ := (derivative P).2) (fun _ h => congrArg Prod.snd h),
    ← integral_mul_const,← integral_mul_const]
  change (∫ x, f x * (direction P x).1 * v.1 ∂rho P) +
    (∫ x, f x * (direction P x).2 * v.2 ∂rho P) = _
  rw [← integral_add ((weighted_integrable f h.fst).mul_const _)
    ((weighted_integrable f h.snd).mul_const _)]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem Typical.witness {P : Measure Pt} {x : ℝ} (hx : Typical P x)
    {v : Pt} (hv : 0 < dot (direction P x) v) :
    (∃ i, tsupport (⇑(probe i)) ⊆ Iio x ∧ 0 < dot (vectorIntegral (derivative P) (probe i)) v) ∧
    (∃ i, tsupport (⇑(probe i)) ⊆ Ioi x ∧ 0 < dot (vectorIntegral (derivative P) (probe i)) v) := by
  let U := {d : Pt | 0 < dot d v}
  have hU : IsOpen U := isOpen_lt continuous_const (by unfold dot; fun_prop)
  obtain ⟨hl,hr⟩ := hx.1 U (hU.mem_nhds hv)
  let g := fun r => dot (direction P r) v
  have hm : Measurable g := by
    have h := direction_meas P
    unfold g dot
    fun_prop
  have hi : Integrable g (rho P) :=
    ((direction_integrable P).fst.mul_const v.1).add ((direction_integrable P).snd.mul_const v.2)
  simp_rw [dot_integral]
  constructor
  · apply detect_positive isOpen_Iio hm hi
    exact (hl (x-1) (by linarith)).trans_le (measure_mono fun _ h => ⟨h.1.2,h.2⟩)
  · apply detect_positive isOpen_Ioi hm hi
    exact (hr (x+1) (by linarith)).trans_le (measure_mono fun _ h => ⟨h.1.1,h.2⟩)

end
end BLBC.Sweep
