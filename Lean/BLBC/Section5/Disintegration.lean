import BLBC.Section5.Testing
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Localization of the determinant identity by disintegration

First condition on spatial position using the spatial marginal of M.
The expected gap between the two ranks converts this marginal to area.
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped NNReal ENNReal
noncomputable section

def width (p : Pt) := min 1 (max 0 (p.2 - p.1))

lemma width_eq {p : Pt} (h : 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1) :
    width p = p.2 - p.1 :=
  (min_eq_right (max_le zero_le_one ((sub_le_self p.2 h.1.le).trans h.2.2.le))).trans
    (max_eq_right (sub_nonneg.mpr h.2.1.le))

lemma width_bounds (p : Pt) : 0 ≤ width p ∧ width p ≤ 1 := gap_bounds ((0,0),p)

lemma width_integrable (κ : Measure Pt) [IsFiniteMeasure κ] : Integrable width κ :=
  Integrable.of_bound (by unfold width; fun_prop) 1 <| Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs,abs_of_nonneg (width_bounds p).1]
    exact (gap_bounds ((0,0),p)).2

def meanWidth (κ : Measure Pt) : ℝ := ∫ p, width p ∂κ

lemma meanWidth_pos {κ : Measure Pt} [IsProbabilityMeasure κ]
    (ho : ∀ᵐ p ∂κ, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1) : 0 < meanWidth κ := by
  have hn : 0 ≤ width := fun p => (width_bounds p).1
  apply lt_of_le_of_ne (integral_nonneg hn)
  intro he
  obtain ⟨p,hp,hz⟩ := (ho.and ((integral_eq_zero_iff_of_nonneg hn (width_integrable κ)).mp he.symm)).exists
  exact (sub_pos.mpr hp.2.1).ne' ((width_eq hp).symm.trans hz)

variable {μ : Measure PairMark} [IsFiniteMeasure μ]

lemma cond_order (ho : ∀ᵐ z ∂μ, 0 < z.2.1 ∧ z.2.1 < z.2.2 ∧ z.2.2 < 1) :
    ∀ᵐ q ∂μ.fst, ∀ᵐ p ∂μ.condKernel q, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 := by
  apply Measure.ae_ae_of_ae_compProd
    (p := fun z : PairMark => 0 < z.2.1 ∧ z.2.1 < z.2.2 ∧ z.2.2 < 1)
  rwa [Measure.disintegrate]

lemma localize_zero {h : PairMark → ℝ} (hi : Integrable h μ)
    (ht : ∀ (φ : Pt →ᵇ ℝ) {K : ℝ≥0}, LipschitzWith K φ →
      HasCompactSupport (⇑φ) → tsupport (⇑φ) ⊆ Ω →
      (∫ z, φ z.1 * h z ∂μ) = 0) :
    ∀ᵐ q ∂μ.fst, q ∈ Ω → (∫ p, h (q,p) ∂μ.condKernel q) = 0 := by
  apply omega_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    hi.integral_condKernel.integrableOn.locallyIntegrableOn
  intro φ hd hs hΩ
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hd.continuous
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hd (by simp)
  have hφ : Integrable (fun z : PairMark => φ z.1 * h z) μ :=
    hi.bdd_mul (hd.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hB z.1)
  simp only [smul_eq_mul,← integral_const_mul]
  rw [Measure.integral_condKernel hφ]
  exact ht (ofNormedAddCommGroup φ hd.continuous B hB) hK hs hΩ

omit [IsFiniteMeasure μ] in
lemma area_pairing (ho : ∀ᵐ z ∂μ, 0 < z.2.1 ∧ z.2.1 < z.2.2 ∧ z.2.2 < 1)
    (ha : (μ.withDensity gapDensity).map Prod.fst = volume.restrict Ω)
    {J : Pt → ℝ} (hJ : Measurable J) (φ : Pt →ᵇ ℝ) (hΩ : tsupport (⇑φ) ⊆ Ω) :
    (∫ q, φ q * J q) = ∫ z, φ z.1 * (width z.2 * J z.1) ∂μ := by
  have hzero : ∀ q ∉ Ω, φ q * J q = 0 := fun q hq => by
    rw [image_eq_zero_of_notMem_tsupport (mt (@hΩ q) hq),zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,← ha,
    integral_map (f := fun q => φ q * J q) measurable_fst.aemeasurable (φ.continuous.measurable.mul hJ).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (f := gapDensity) (by unfold gapDensity; fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ho] with z hz
  rw [smul_eq_mul,gapDensity,ENNReal.toReal_ofReal (sub_nonneg.mpr hz.2.1.le),width_eq hz]
  ring


lemma partials_measurable (U : Pt → ℝ) : Measurable (partials U) :=
  (measurable_fderiv_apply_const ℝ U (1,0)).prodMk (measurable_fderiv_apply_const ℝ U (0,1))

lemma partials_bound {U : Pt → ℝ} {C : ℝ≥0} (hu : LipschitzWith C U) (q : Pt) :
    |(partials U q).1| ≤ C ∧ |(partials U q).2| ≤ C := by
  have h (v : Pt) (hv : ‖v‖ ≤ 1) : ‖fderiv ℝ U q v‖ ≤ C :=
    ((fderiv ℝ U q).le_opNorm v).trans
      ((mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hu) hv (norm_nonneg _) C.coe_nonneg).trans
        (mul_one _).le)
  exact ⟨h (1,0) (by simp [Prod.norm_def]),h (0,1) (by simp [Prod.norm_def])⟩

lemma jac_bound {U V : Pt → ℝ} {C D : ℝ≥0} (hu : LipschitzWith C U)
    (hv : LipschitzWith D V) (q : Pt) :
    |det2 (partials U q) (partials V q)| ≤ 2*(C:ℝ)*D := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,two_mul,add_mul]
  exact add_le_add
    (mul_le_mul (partials_bound hu q).1 (partials_bound hv q).2 (abs_nonneg _) C.coe_nonneg)
    (mul_le_mul (partials_bound hu q).2 (partials_bound hv q).1 (abs_nonneg _) C.coe_nonneg)

lemma wedge_integrable (κ : Measure Pt) [IsFiniteMeasure κ] (f g : ℝ →ᵇ ℝ) :
    Integrable (fun p : Pt => wedge f g p.1 p.2) κ :=
  Integrable.of_bound (by unfold wedge; fun_prop) (2*‖f‖*‖g‖)
    (Eventually.of_forall fun p => wedge_bound _ _ _ _)

def bracket (κ : Measure Pt) (f g : ℝ → ℝ) : ℝ := ∫ p, wedge f g p.1 p.2 ∂κ

theorem localize_det (ho : ∀ᵐ z ∂μ, 0 < z.2.1 ∧ z.2.1 < z.2.2 ∧ z.2.2 < 1)
    (ha : (μ.withDensity gapDensity).map Prod.fst = volume.restrict Ω)
    {U V : Pt → ℝ} {C D : ℝ≥0} (hu : LipschitzWith C U) (hv : LipschitzWith D V)
    (f g : ℝ →ᵇ ℝ) (ht : ∀ (φ : Pt →ᵇ ℝ) {K : ℝ≥0}, LipschitzWith K φ →
      HasCompactSupport (⇑φ) → tsupport (⇑φ) ⊆ Ω →
      (∫ q, φ q * det2 (partials U q) (partials V q)) =
        ∫ z, φ z.1 * wedge f g z.2.1 z.2.2 ∂μ) :
    ∀ᵐ q ∂μ.fst, q ∈ Ω → bracket (μ.condKernel q) f g =
      meanWidth (μ.condKernel q) * det2 (partials U q) (partials V q) := by
  let J := fun q => det2 (partials U q) (partials V q)
  have hj : Measurable J := by
    have h₁ := partials_measurable U
    have h₂ := partials_measurable V
    unfold J det2
    fun_prop
  let W := fun z : PairMark => wedge f g z.2.1 z.2.2
  let Z := fun z : PairMark => width z.2 * J z.1
  have hw : Integrable W μ := Integrable.of_bound (by unfold W wedge; fun_prop) (2*‖f‖*‖g‖)
    (Eventually.of_forall fun z => wedge_bound _ _ _ _)
  have hz : Integrable Z μ := by
    apply Integrable.of_bound (by unfold Z width; fun_prop) (2*(C:ℝ)*D)
    filter_upwards with z
    unfold Z
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (width_bounds z.2).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (width_bounds z.2).2).trans (jac_bound hu hv _)
  have htest (φ : Pt →ᵇ ℝ) {K : ℝ≥0} (hφ : LipschitzWith K φ)
      (hs : HasCompactSupport (⇑φ)) (hΩ : tsupport (⇑φ) ⊆ Ω) :
      (∫ z, φ z.1 * (W z - Z z) ∂μ) = 0 := by
    have h (a : PairMark → ℝ) (hi : Integrable a μ) :
        Integrable (fun z => φ z.1 * a z) μ :=
      hi.bdd_mul (φ.continuous.comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun z => norm_coe_le_norm φ z.1)
    simp only [mul_sub]
    rw [integral_sub (h W hw) (h Z hz),sub_eq_zero]
    exact (ht φ hφ hs hΩ).symm.trans (area_pairing ho ha hj φ hΩ)
  filter_upwards [localize_zero (hw.sub hz) htest] with q hq hΩ
  have h := hq hΩ
  change (∫ p : Pt, wedge f g p.1 p.2 - width p * J q ∂μ.condKernel q) = 0 at h
  rw [integral_sub (wedge_integrable _ f g) ((width_integrable _).mul_const _),
    integral_mul_const,sub_eq_zero] at h
  exact h

end
end BLBC.Sweep
