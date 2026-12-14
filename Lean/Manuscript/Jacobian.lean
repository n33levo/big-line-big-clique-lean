import Manuscript.Weak

/-! Weak Jacobian convergence from the smooth divergence identity.
The estimate is applied twice, using antisymmetry for the second term. -/
namespace BLBC.Sweep.Jacobian.Manuscript
open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped NNReal ENNReal Convolution ContDiff
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 3200
variable {f g φ : Pt → ℝ} {C D K : ℝ≥0} {v : Pt}
attribute [local instance] haar

variable {f' : Pt → ℝ} {C' : ℝ≥0}

lemma integrable_product (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (hf : LipschitzWith C f) (hg : LipschitzWith D g) :
    Integrable (fun x => φ x * det2 (partials f x) (partials g x)) := by
  refine ((hφ.integrable_of_hasCompactSupport hs).norm.mul_const
    (2*(C:ℝ)*D)).mono' (test_meas hφ f g).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact test_norm hf hg le_rfl

lemma pairing_sub (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (hf : LipschitzWith C f) (hf' : LipschitzWith C' f') (hg : LipschitzWith D g) :
    pairing φ (fun x => f x - f' x) g = pairing φ f g - pairing φ f' g := by
  unfold pairing
  rw [← integral_sub (integrable_product hφ hs hf hg) (integrable_product hφ hs hf' hg)]
  apply integral_congr_ae
  filter_upwards [hf.ae_differentiableAt (μ := volume),hf'.ae_differentiableAt (μ := volume)]
    with x h h'
  have e : fderiv ℝ (fun y => f y - f' y) x = fderiv ℝ f x - fderiv ℝ f' x :=
    (h.hasFDerivAt.sub h'.hasFDerivAt).fderiv
  simp only [det2,partials,e,sub_apply]
  ring

lemma small_first {F G : ℕ → Pt → ℝ} (hφ : LipschitzWith K φ) (hs : HasCompactSupport φ)
    (hf : ∀ n, LipschitzWith C (F n)) (hg : ∀ n, LipschitzWith D (G n))
    (h : TendstoUniformlyOn F (fun _ => 0) atTop (neighborhood φ)) :
    Tendsto (fun n => pairing φ (F n) (G n)) atTop (𝓝 0) := by
  let B := 2 * (K:ℝ) * D * volume.real (neighborhood φ)
  have hB : 0 ≤ B := by unfold B; positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let a := ε / (B+1)
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h a ha] with n hn
  have hb (x : Pt) (hx : x ∈ neighborhood φ) : |F n x| ≤ a := by
    simpa [Real.dist_eq] using (hn x hx).le
  rw [Real.dist_eq,sub_zero]
  calc
    _ ≤ _ := pairing_bound hφ hs (hf n) (hg n) ha.le hb
    _ = a * B := by unfold B; ring
    _ < a * (B+1) := mul_lt_mul_of_pos_left (lt_add_one _) ha
    _ = ε := div_mul_cancel₀ _ (by positivity : B+1 ≠ 0)

lemma weak_first {F G : ℕ → Pt → ℝ} (hφ : LipschitzWith K φ) (hs : HasCompactSupport φ)
    (hf : ∀ n, LipschitzWith C (F n)) (hg : ∀ n, LipschitzWith D (G n))
    (hf' : LipschitzWith C' f) (h : TendstoUniformlyOn F f atTop (neighborhood φ)) :
    Tendsto (fun n => pairing φ (F n) (G n) - pairing φ f (G n)) atTop (𝓝 0) := by
  have hu : TendstoUniformlyOn (fun n x => F n x - f x) (fun _ => 0) atTop (neighborhood φ) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn x hx
    simpa [Real.dist_eq,abs_sub_comm] using hn x hx
  apply (small_first hφ hs (fun n => (hf n).sub hf') hg hu).congr'
  exact Eventually.of_forall fun n => pairing_sub hφ.continuous hs (hf n) hf' (hg n)

/-- The weak Jacobian convergence on page 11. The two Lipschitz constants
may differ. Convergence of the functions is uniform on compact sets. -/
theorem weak {F G : ℕ → Pt → ℝ} (hφ : LipschitzWith K φ) (hs : HasCompactSupport φ)
    (hF : ∀ n, LipschitzWith C (F n)) (hG : ∀ n, LipschitzWith D (G n))
    (hf : LipschitzWith C f) (hg : LipschitzWith D g)
    (h₁ : ∀ S, IsCompact S → TendstoUniformlyOn F f atTop S)
    (h₂ : ∀ S, IsCompact S → TendstoUniformlyOn G g atTop S) :
    Tendsto (fun n => ∫ x, φ x * det2 (partials (F n) x) (partials (G n) x)) atTop
      (𝓝 (∫ x, φ x * det2 (partials f x) (partials g x))) := by
  have hK : IsCompact (neighborhood φ) := IsCompact.cthickening hs
  have a := weak_first hφ hs hF hG hf (h₁ _ hK)
  have b := weak_first hφ hs hG (fun _ => hf) hg (h₂ _ hK)
  have h := (a.sub b).add_const (pairing φ f g)
  rw [sub_zero,zero_add] at h
  apply h.congr'
  filter_upwards with n
  change pairing φ (F n) (G n) - pairing φ f (G n) -
    (pairing φ (G n) f - pairing φ g f) + pairing φ f g = pairing φ (F n) (G n)
  rw [pairing_flip φ (G n) f,pairing_flip φ g f]
  ring

end
end BLBC.Sweep.Jacobian.Manuscript
