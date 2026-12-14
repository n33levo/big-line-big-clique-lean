import BLBC.Section5.Prefix
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Difference quotients for the Jacobian of two Lipschitz functions

Use the two oriented triangles in a small coordinate square. Forward
differences commute exactly. In the discrete divergence the second
differences therefore cancel before any passage to the limit.
-/
namespace BLBC.Sweep.Jacobian
open MeasureTheory Filter Topology Metric
open scoped NNReal
noncomputable section

abbrev e₁ : Pt := (1,0)
abbrev e₂ : Pt := (0,1)

def delta (t : ℝ) (v : Pt) (f : Pt → ℝ) (x : Pt) : ℝ :=
  t⁻¹ * (f (x + t • v) - f x)

variable {f g φ : Pt → ℝ} {C D K : ℝ≥0} {t : ℝ} {v : Pt}

lemma delta_cont (t : ℝ) (v : Pt) (hf : Continuous f) : Continuous (delta t v f) := by
  unfold delta
  fun_prop

lemma delta_bound (hf : LipschitzWith C f) (ht : 0 < t) (hv : ‖v‖ ≤ 1) (x : Pt) :
    |delta t v f x| ≤ C := by
  rw [delta,abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,← Real.norm_eq_abs]
  apply (hf.norm_sub_le _ _).trans
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_comm t (C:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht.le hv) C.coe_nonneg

def discrete (t : ℝ) (f g : Pt → ℝ) (x : Pt) : ℝ :=
  delta t e₁ f x * delta t e₂ g (x + t • e₁) -
  delta t e₂ f x * delta t e₁ g (x + t • e₂)

lemma divergence (t : ℝ) (f g : Pt → ℝ) (x : Pt) :
    discrete t f g x =
      delta t e₁ (fun y => f y * delta t e₂ g y) x -
      delta t e₂ (fun y => f y * delta t e₁ g y) x := by
  unfold discrete delta
  rw [add_right_comm x (t • e₁) (t • e₂)]
  ring_nf

lemma delta_shift (t : ℝ) (v w : Pt) (g : Pt → ℝ) (x : Pt) :
    delta t w g (x+t • v) = delta t (v+w) g x - delta t v g x := by
  unfold delta
  rw [smul_add,← add_assoc]
  ring_nf

lemma delta_limit {x : Pt} (hf : DifferentiableAt ℝ f x) (v : Pt) :
    Tendsto (fun t => delta t v f x) (𝓝[>] (0:ℝ)) (𝓝 (fderiv ℝ f x v)) :=
  (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right

lemma discrete_limit {x : Pt} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    Tendsto (fun t => discrete t f g x) (𝓝[>] (0:ℝ))
      (𝓝 (det2 (partials f x) (partials g x))) := by
  have hs (v w : Pt) : Tendsto (fun t => delta t w g (x + t • v)) (𝓝[>] (0:ℝ))
      (𝓝 (fderiv ℝ g x w)) := by
    have h := (delta_limit hg (v+w)).sub (delta_limit hg v)
    rw [map_add,add_sub_cancel_left] at h
    exact h.congr' (Eventually.of_forall fun _ => (delta_shift _ _ _ _ _).symm)
  exact ((delta_limit hf e₁).mul (hs e₁ e₂)).sub ((delta_limit hf e₂).mul (hs e₂ e₁))

lemma discrete_bound (hf : LipschitzWith C f) (hg : LipschitzWith D g)
    (ht : 0 < t) (x : Pt) : |discrete t f g x| ≤ 2 * C * (D:ℝ) := by
  have h₁ : ‖e₁‖ ≤ 1 := by simp [e₁,Prod.norm_def]
  have h₂ : ‖e₂‖ ≤ 1 := by simp [e₂,Prod.norm_def]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,two_mul,add_mul]
  exact add_le_add
    (mul_le_mul (delta_bound hf ht h₁ _) (delta_bound hg ht h₂ _) (abs_nonneg _) C.coe_nonneg)
    (mul_le_mul (delta_bound hf ht h₂ _) (delta_bound hg ht h₁ _) (abs_nonneg _) C.coe_nonneg)

def pairing (φ f g : Pt → ℝ) : ℝ := ∫ x, φ x * det2 (partials f x) (partials g x)

lemma pairing_limit (hf : LipschitzWith C f) (hg : LipschitzWith D g)
    (hφ : Continuous φ) (hφ' : HasCompactSupport φ) :
    Tendsto (fun t : ℝ => ∫ x, φ x * discrete t f g x) (𝓝[>] 0) (𝓝 (pairing φ f g)) := by
  let _ : (volume : Measure Pt).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖ * (2*C*(D:ℝ)))
  · filter_upwards with t
    have h : Continuous (discrete t f g) := by
      unfold discrete delta
      have hf₁ := hf.continuous
      have hg₁ := hg.continuous
      fun_prop
    exact (hφ.mul h).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (discrete_bound hf hg ht x) (norm_nonneg _)
  · exact (hφ.integrable_of_hasCompactSupport hφ').norm.mul_const _
  · filter_upwards [hf.ae_differentiableAt (μ := volume),hg.ae_differentiableAt (μ := volume)]
      with x h₁ h₂
    exact (discrete_limit h₁ h₂).const_mul _

/-- Translation of variables moves the outer difference to the test.
Only the test is required to have compact support. -/
lemma shift_integral (t : ℝ) (v : Pt) (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (hf : Continuous f) :
    (∫ x, φ x * delta t v f x) = ∫ x, delta t (-v) φ x * f x := by
  let _ : (volume : Measure Pt).IsAddRightInvariant := by rw [Measure.volume_eq_prod]; infer_instance
  have h₁ : Integrable (fun x => φ x * f (x + t • v)) volume :=
    (hφ.mul (hf.comp (continuous_add_const _))).integrable_of_hasCompactSupport hs.mul_right
  have h₂ : Integrable (fun x => φ x * f x) volume :=
    (hφ.mul hf).integrable_of_hasCompactSupport hs.mul_right
  have h₃ : Integrable (fun x => φ (x + t • (-v)) * f x) volume :=
    ((hφ.comp (continuous_add_const _)).mul hf).integrable_of_hasCompactSupport
      (hs.comp_homeomorph (Homeomorph.addRight (t • (-v)))).mul_right
  have he : (∫ x, φ x * f (x + t • v)) = ∫ x, φ (x + t • (-v)) * f x := by
    rw [← integral_add_right_eq_self (fun x => φ x * f (x + t • v)) (t • (-v))]
    simp
  unfold delta
  simp_rw [mul_left_comm (φ _) (t⁻¹),mul_assoc (t⁻¹),mul_sub (φ _),sub_mul]
  rw [integral_const_mul,integral_const_mul,integral_sub h₁ h₂,integral_sub h₃ h₂,he]


def neighborhood (φ : Pt → ℝ) := cthickening 1 (tsupport φ)

lemma delta_outside (ht : 0 < t) (ht' : t ≤ 1) (hv : ‖v‖ ≤ 1)
    {x : Pt} (hx : x ∉ neighborhood φ) : delta t v φ x = 0 := by
  have h₁ : φ x = 0 := by
    by_contra hn
    exact hx (self_subset_cthickening _ (subset_tsupport φ hn))
  have h₂ : φ (x+t • v) = 0 := by
    by_contra hn
    apply hx
    apply mem_cthickening_of_dist_le _ _ _ _ (subset_tsupport φ hn)
    rw [dist_eq_norm,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact (mul_le_of_le_one_right ht.le hv).trans ht'
  simp [delta,h₁,h₂]

lemma flux_bound (hφ : LipschitzWith K φ) (hs : HasCompactSupport φ)
    (hf : Continuous f) (hg : LipschitzWith D g)
    {a : ℝ} (ha : 0 ≤ a) (hb : ∀ x ∈ neighborhood φ, |f x| ≤ a)
    (ht : 0 < t) (ht' : t ≤ 1) {w : Pt} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |∫ x, φ x * delta t v (fun y => f y * delta t w g y) x| ≤
      (K * (a * D)) * volume.real (neighborhood φ) := by
  rw [shift_integral (f := fun y => f y * delta t w g y) t v hφ.continuous hs
    (hf.mul (delta_cont t w hg.continuous))]
  have hneg : ‖-v‖ ≤ 1 := by rwa [norm_neg]
  have hK : IsCompact (neighborhood φ) := IsCompact.cthickening hs
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := neighborhood φ)
    (fun x hx => by rw [delta_outside ht ht' hneg hx,zero_mul]),← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
  intro x hx
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  exact mul_le_mul (delta_bound hφ ht hneg x)
    (mul_le_mul (hb x hx) (delta_bound hg ht hw x) (abs_nonneg _) ha)
    (by positivity) K.coe_nonneg

/-- A direct weak estimate requiring smallness only of the undifferentiated
first function on a fixed neighborhood of the support of the test. -/
theorem pairing_bound (hφ : LipschitzWith K φ) (hs : HasCompactSupport φ)
    (hf : LipschitzWith C f) (hg : LipschitzWith D g)
    {a : ℝ} (ha : 0 ≤ a) (hb : ∀ x ∈ neighborhood φ, |f x| ≤ a) :
    |pairing φ f g| ≤ 2 * (K * (a * D) * volume.real (neighborhood φ)) := by
  apply le_of_tendsto (pairing_limit hf hg hφ.continuous hs).abs
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hint (v w : Pt) :
      Integrable (fun x => φ x * delta t v (fun y => f y * delta t w g y) x) volume :=
    (hφ.continuous.mul (delta_cont _ _ (hf.continuous.mul (delta_cont _ _ hg.continuous)))).integrable_of_hasCompactSupport hs.mul_right
  simp_rw [divergence,mul_sub (φ _)]
  rw [integral_sub (hint e₁ e₂) (hint e₂ e₁),two_mul]
  have h₁ : ‖e₁‖ ≤ 1 := by simp [e₁,Prod.norm_def]
  have h₂ : ‖e₂‖ ≤ 1 := by simp [e₂,Prod.norm_def]
  apply (abs_sub _ _).trans
  exact add_le_add (flux_bound hφ hs hf.continuous hg ha hb ht.1 ht.2 h₁ h₂)
    (flux_bound hφ hs hf.continuous hg ha hb ht.1 ht.2 h₂ h₁)

end
end BLBC.Sweep.Jacobian
