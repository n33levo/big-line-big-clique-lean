import Manuscript.Products
/-! The Lipschitz divergence formula on any compact neighbourhood
containing the smooth supports. In expanded form the second pairing
is the difference of the two terms with derivatives on the test. -/
namespace BLBC.Sweep.Jacobian.Manuscript
open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped NNReal ENNReal Convolution ContDiff
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 3200
variable {f g φ : Pt → ℝ} {C D K : ℝ≥0} {v : Pt}
attribute [local instance] haar

lemma smooth_swap (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    pairing φ f g = - pairing f φ g := by
  have hi (v w) : Integrable (fun x => part φ v x * current f g w x) :=
    ((part_smooth hφ v).continuous.mul (current_smooth hf hg w).continuous
      ).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v).mul_right
  rw [smooth_divergence hφ hs hf hg,show ∀ x y : ℝ, -x+y = -(x-y) from fun x y => by ring,← integral_sub (hi _ _) (hi _ _)]
  apply congrArg Neg.neg
  unfold pairing
  apply integral_congr_ae
  filter_upwards with x
  simp only [part,current,det2,partials,e₁,e₂]
  ring

lemma form_left {S : Set Pt} (hs : tsupport φ ⊆ S) (f g : Pt → ℝ) :
    form S φ f g = pairing φ f g := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : φ x = 0 := by_contra fun h => hx (hs (subset_tsupport φ h))
  rw [productTest,hz,zero_mul]

lemma form_middle {S : Set Pt} (hs : tsupport φ ⊆ S) (f g : Pt → ℝ) :
    form S f φ g = pairing f φ g := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz (v : Pt) : fderiv ℝ φ x v = 0 := by
    by_contra h
    exact hx (hs (tsupport_fderiv_apply_subset ℝ v (subset_tsupport _ h)))
  simp [productTest,det2,partials,hz]

theorem lipschitz_divergence (hφ : LipschitzWith K φ) (hs : HasCompactSupport φ)
    (hf : LipschitzWith C f) (hg : LipschitzWith D g) :
    pairing φ f g = - pairing f φ g := by
  let S := neighborhood φ
  have hc : IsCompact S := IsCompact.cthickening hs
  have hu : tsupport φ ⊆ S := self_subset_cthickening _
  have hm (n) : tsupport (moll n φ) ⊆ S :=
    (moll_supp _ _).trans (cthickening_mono (by norm_num : (1:ℝ)/2 ≤ 1) _)
  have hsm (n) : HasCompactSupport (moll n φ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (hm n)
  rw [← form_left hu,← form_middle hu]
  refine tendsto_nhds_unique (form_converges hc hφ.continuous hf hg)
    ((form_converges hc hf.continuous hφ hg).neg.congr' ?_)
  filter_upwards with n
  rw [form_left (hm n),form_middle (hm n)]
  exact (smooth_swap (moll_smooth hφ.continuous n) (hsm n)
    (moll_smooth hf.continuous n) (moll_smooth hg.continuous n)).symm

theorem pairing_bound (hφ : LipschitzWith K φ) (hs : HasCompactSupport φ)
    (hf : LipschitzWith C f) (hg : LipschitzWith D g)
    {a : ℝ} (ha : 0 ≤ a) (hb : ∀ x ∈ neighborhood φ, |f x| ≤ a) :
    |pairing φ f g| ≤ 2 * (K * (a * D) * volume.real (neighborhood φ)) := by
  have hc : IsCompact (neighborhood φ) := IsCompact.cthickening hs
  have hu : tsupport φ ⊆ neighborhood φ := self_subset_cthickening _
  rw [lipschitz_divergence hφ hs hf hg,abs_neg,← form_middle hu,← Real.norm_eq_abs]
  unfold form
  refine (norm_setIntegral_le_of_norm_le_const hc.measure_lt_top
    (fun x hx => test_norm hφ hg (hb x hx))).trans_eq ?_
  ring

end
end BLBC.Sweep.Jacobian.Manuscript
