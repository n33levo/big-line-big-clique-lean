import Manuscript.Mollify

/-! Mollification commutes with the weak gradient. Differentiating under
the convolution integral is valid at each centre by translation of the
Rademacher null set and domination by the Lipschitz constant. -/
namespace BLBC.Sweep.Jacobian.Manuscript
open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped NNReal ENNReal Convolution ContDiff
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 3200
variable {f g φ : Pt → ℝ} {C D K : ℝ≥0} {v : Pt}
local instance haarHere : (volume : Measure Pt).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

def part (f : Pt → ℝ) (v x : Pt) := fderiv ℝ f x v

lemma part_bdd (hf : LipschitzWith C f) (hv : ‖v‖ ≤ 1) (x : Pt) :
    ‖part f v x‖ ≤ C :=
  ((fderiv ℝ f x).le_opNorm v).trans
    ((mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hf) hv (norm_nonneg _) C.coe_nonneg).trans
      (mul_one _).le)

lemma part_moll (hf : LipschitzWith C f) (hv : ‖v‖ ≤ 1) (n) (x : Pt) :
    part (moll n f) v x = moll n (part f v) x := by
  have hd := (moll_smooth hf.continuous n).differentiable (by simp) x
  apply tendsto_nhds_unique (delta_limit hd v)
  have h : Tendsto (fun t => ∫ y, k n y * delta t v f (x-y)) (𝓝[>] 0)
      (𝓝 (∫ y, k n y * part f v (x-y))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => k n y * C)
    · filter_upwards with t
      exact (k_int n).aestronglyMeasurable.mul
        ((delta_cont t v hf.continuous).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      filter_upwards with y
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (k_pos _ _)]
      exact mul_le_mul_of_nonneg_left (delta_bound hf ht hv _) (k_pos _ _)
    · exact (k_int n).mul_const _
    · filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae
        (hf.ae_differentiableAt (μ := volume))] with y hy
      exact (delta_limit hy v).const_mul _
  refine h.congr' (.of_forall fun t => ?_)
  change (∫ y, k n y * delta t v f (x-y)) = delta t v (moll n f) x
  conv_rhs => unfold delta
  rw [moll_eq,moll_eq,← integral_sub (moll_int hf.continuous n (x+t • v))
    (moll_int hf.continuous n x),← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [delta,sub_add_eq_add_sub]
  ring

lemma part_limit (hf : LipschitzWith C f) (hv : ‖v‖ ≤ 1) :
    ∀ᵐ x ∂(volume : Measure Pt), Tendsto (fun n => part (moll n f) v x) atTop
      (𝓝 (part f v x)) := by
  simp_rw [part_moll hf hv]
  have hi : LocallyIntegrable (part f v) := by
    apply locallyIntegrable_iff.mpr
    intro s hs
    exact IntegrableOn.of_bound hs.measure_lt_top
      (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable C
      (.of_forall (part_bdd hf hv))
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := kernel) (K := 2) Fields.radius_zero _ hi
  filter_upwards with n
  change Fields.radius n ≤ 2*(Fields.radius n/2)
  linarith

lemma gradient_ae (hf : LipschitzWith C f) :
    ∀ᵐ x ∂(volume : Measure Pt), Tendsto (fun n => partials (moll n f) x) atTop
      (𝓝 (partials f x)) := by
  filter_upwards [part_limit hf (v := e₁) (by simp [e₁,Prod.norm_def]),
    part_limit hf (v := e₂) (by simp [e₂,Prod.norm_def])] with x h₁ h₂
  exact h₁.prodMk_nhds h₂

lemma grad_norm (hf : LipschitzWith C f) (x) : ‖partials f x‖ ≤ C := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le_iff.mpr (partials_bound hf x)

theorem gradient_L2 (hf : LipschitzWith C f) {S : Set Pt} (hs : IsCompact S) :
    let μ := (volume : Measure Pt).restrict S
    letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
    Tendsto (fun n => (MemLp.of_bound (μ := μ) (p := 2)
      (partials_measurable (moll n f)).aestronglyMeasurable C
      (.of_forall (grad_norm (moll_lip hf n)))).toLp (partials (moll n f))) atTop
      (𝓝 ((MemLp.of_bound (μ := μ) (p := 2) (partials_measurable f).aestronglyMeasurable C
        (.of_forall (grad_norm hf))).toLp (partials f))) := by
  intro μ inst
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
  apply Fields.Manuscript.bounded_L2 μ _ _ (fun _ => partials_measurable _) (partials_measurable _)
    C (fun n => .of_forall (grad_norm (moll_lip hf n))) (.of_forall (grad_norm hf))
  exact ae_restrict_of_ae ((gradient_ae hf).mono fun x hx => by
    simpa only [sub_self] using hx.sub_const (partials f x))

end
end BLBC.Sweep.Jacobian.Manuscript
