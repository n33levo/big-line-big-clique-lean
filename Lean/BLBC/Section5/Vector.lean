import BLBC.Section5.Rectangles
import Mathlib.MeasureTheory.VectorMeasure.Prod
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Integrals and products of the two signed measures
-/
namespace BLBC.Sweep
open MeasureTheory Filter BoundedContinuousFunction
open scoped ENNReal
noncomputable section

lemma finite_variation (σ : SignedMeasure ℝ) : IsFiniteMeasure σ.variation := by
  rw [← SignedMeasure.totalVariation_eq_variation]
  infer_instance

lemma signed_integrable (σ : SignedMeasure ℝ) (f : ℝ →ᵇ ℝ) : σ.Integrable (⇑f) := by
  let := finite_variation σ
  exact Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun x => norm_coe_le_norm f x)

variable {κ : Measure Pt} [IsFiniteMeasure κ]

lemma weighted_marginal (f : ℝ →ᵇ ℝ) {g : ℝ → ℝ} (hg : UnitTest g) (hn : 0 ≤ g)
    {u v : Pt → ℝ} (hu : Measurable u) (hv : Measurable v) :
    (∫ᵛ x, f x ∂<•(κ.withDensityᵥ (fun p => g (v p))).map u) =
      ∫ p, f (u p) * g (v p) ∂κ := by
  let d := fun p => ENNReal.ofReal (g (v p))
  have hd : Measurable d := (hg.1.comp hv).ennreal_ofReal
  have hl : (∫⁻ p, d p ∂κ) ≠ ∞ := by
    unfold d
    rw [← ofReal_integral_eq_lintegral_ofReal (hg.integrable hv)
      (Eventually.of_forall fun p => hn (v p))]
    exact ENNReal.ofReal_ne_top
  have he := withDensityᵥ_toReal hd.aemeasurable hl
  have he' : (fun p => (d p).toReal) = (fun p => g (v p)) :=
    funext fun p => ENNReal.toReal_ofReal (hn _)
  rw [he'] at he
  let := isFiniteMeasure_withDensity hl
  rw [he,VectorMeasure.integral_map hu f.continuous.aestronglyMeasurable
    (show (κ.withDensity d).toSignedMeasure.Integrable (⇑f ∘ u) by
      rw [VectorMeasure.Integrable,Measure.variation_toSignedMeasure]
      exact Integrable.of_bound (f.continuous.measurable.comp hu).aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun p => norm_coe_le_norm f (u p))),
    VectorMeasure.integral_toSignedMeasure,integral_withDensity_eq_integral_toReal_smul hd
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with p
  rw [smul_eq_mul,show (d p).toReal = g (v p) from congrFun he' p,mul_comm]

lemma signed_integral (f : ℝ →ᵇ ℝ) {g : ℝ → ℝ} (hg : UnitTest g) (hn : 0 ≤ g) :
    (∫ᵛ x, f x ∂<•signed κ g) = bracket κ f g := by
  have hi {u v : Pt → ℝ} (hu : Measurable u) (hv : Measurable v) :
      Integrable (fun p => f (u p) * g (v p)) κ :=
    (hg.integrable hv).bdd_mul (f.continuous.measurable.comp hu).aestronglyMeasurable
      (Eventually.of_forall fun p => norm_coe_le_norm f (u p))
  rw [signed,VectorMeasure.integral_sub_vectorMeasure (signed_integrable _ f)
    (signed_integrable _ f),weighted_marginal f hg hn measurable_fst measurable_snd,
    weighted_marginal f hg hn measurable_snd measurable_fst,
    ← integral_sub (hi measurable_fst measurable_snd) (hi measurable_snd measurable_fst)]
  rfl

def vectorIntegral (D : SignedMeasure ℝ × SignedMeasure ℝ) (f : ℝ → ℝ) : Pt :=
  (∫ᵛ x, f x ∂<•D.1,∫ᵛ x, f x ∂<•D.2)

theorem vectorIntegral_eq (f : ℝ →ᵇ ℝ) : vectorIntegral (derivative κ) f = moment κ f := by
  simp only [vectorIntegral,derivative,VectorMeasure.integral_neg_vectorMeasure,
    signed_integral f clip_test (fun x => (clip_mem x).1),signed_integral f one_test
      (fun _ => zero_le_one),moment]
  rw [bracket_flip κ f (fun _ => 1)]

def exterior (D : SignedMeasure ℝ × SignedMeasure ℝ) : SignedMeasure Pt :=
  D.1.prod D.2 (ContinuousLinearMap.mul ℝ ℝ) - D.2.prod D.1 (ContinuousLinearMap.mul ℝ ℝ)

omit [IsFiniteMeasure κ] in
lemma exterior_apply (A B : Set ℝ) :
    exterior (derivative κ) (A ×ˢ B) = det2 (onSet κ A) (onSet κ B) := by
  let := finite_variation (derivative κ).1
  let := finite_variation (derivative κ).2
  rw [exterior,sub_apply,VectorMeasure.prod_apply,VectorMeasure.prod_apply]
  rfl

theorem exterior_eq (hr : Rectangles κ) :
    exterior (derivative κ) = κ.toSignedMeasure - (κ.map Prod.swap).toSignedMeasure := by
  have h (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      exterior (derivative κ) (A ×ˢ B) =
        (κ.toSignedMeasure - (κ.map Prod.swap).toSignedMeasure) (A ×ˢ B) := by
    rw [exterior_apply,← hr A B hA hB,sub_apply,
      Measure.toSignedMeasure_apply_measurable (hA.prod hB),
      Measure.toSignedMeasure_apply_measurable (hA.prod hB),measureReal_def,
      measureReal_def,measureReal_def,Measure.map_apply measurable_swap (hA.prod hB)]
    rw [show Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A by ext x; exact and_comm]
  apply VectorMeasure.ext_of_generateFrom _ _ generateFrom_prod.symm isPiSystem_prod
  · rw [← Set.univ_prod_univ]
    exact h _ _ MeasurableSet.univ MeasurableSet.univ
  · rintro _ ⟨A,hA,B,hB,rfl⟩
    exact h _ _ hA hB

/-- The restriction of D₁ ⊗ D₂ − D₂ ⊗ D₁ to x < y is exactly the pair measure. -/
theorem exterior_restrict (hr : Rectangles κ)
    (ho : ∀ᵐ p ∂κ, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1) :
    (exterior (derivative κ)).restrict {p | p.1 < p.2} = κ.toSignedMeasure := by
  have ht : MeasurableSet {p : Pt | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  ext S hS
  rw [exterior_eq hr,VectorMeasure.restrict_apply _ ht hS,sub_apply,
    Measure.toSignedMeasure_apply_measurable (hS.inter ht),
    Measure.toSignedMeasure_apply_measurable (hS.inter ht),Measure.toSignedMeasure_apply_measurable hS]
  have he : S ∩ {p : Pt | p.1 < p.2} =ᵐ[κ] S := by
    filter_upwards [ho] with p hp
    simp [hp.2.1]
  have hz : Prod.swap ⁻¹' (S ∩ {p : Pt | p.1 < p.2}) =ᵐ[κ] (∅ : Set Pt) := by
    filter_upwards [ho] with p hp
    simp [hp.2.1.not_gt]
  simp only [measureReal_def,Measure.map_apply measurable_swap (hS.inter ht),
    measure_congr he,measure_congr hz,measure_empty,ENNReal.toReal_zero,sub_zero]

end
end BLBC.Sweep
