import Manuscript.Divergence

/-! Strong local L² convergence implies convergence in measure. On
compact sets the determinant is uniformly bounded, so subsequences
and dominated convergence give convergence of the tested products. -/
namespace BLBC.Sweep.Jacobian.Manuscript
open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped NNReal ENNReal Convolution ContDiff
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 3200
variable {f g φ : Pt → ℝ} {C D K : ℝ≥0} {v : Pt}
attribute [local instance] haar

def productTest (a f g : Pt → ℝ) (x : Pt) := a x * det2 (partials f x) (partials g x)
def form (S : Set Pt) (a f g : Pt → ℝ) := ∫ x in S, productTest a f g x

lemma test_meas (h : Continuous φ) (f g : Pt → ℝ) : Measurable (productTest φ f g) := by
  have hf := partials_measurable f
  have hg := partials_measurable g
  exact h.measurable.mul ((hf.fst.mul hg.snd).sub (hf.snd.mul hg.fst))

lemma test_norm (hf : LipschitzWith C f) (hg : LipschitzWith D g) {x : Pt} {A : ℝ}
    (ha : |φ x| ≤ A) : ‖productTest φ f g x‖ ≤ A * (2 * (C:ℝ) * D) := by
  obtain ⟨a,b⟩ := partials_bound hf x
  obtain ⟨c,d⟩ := partials_bound hg x
  rw [productTest,Real.norm_eq_abs,abs_mul]
  refine mul_le_mul ha ?_ (abs_nonneg _) ((abs_nonneg _).trans ha)
  unfold det2
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul a d (abs_nonneg _) C.coe_nonneg)
    (mul_le_mul b c (abs_nonneg _) C.coe_nonneg)).trans_eq (by ring)

lemma grad_measure {S : Set Pt} (hS : IsCompact S) (hf : LipschitzWith C f) :
    TendstoInMeasure (volume.restrict S) (fun n => partials (moll n f)) atTop (partials f) :=
  (tendstoInMeasure_of_tendsto_Lp (gradient_L2 hf hS)).congr
    (fun _ => MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)

lemma form_converges {S : Set Pt} (hS : IsCompact S) (hφ : Continuous φ)
    (hf : LipschitzWith C f) (hg : LipschitzWith D g) :
    Tendsto (fun n => form S (moll n φ) (moll n f) (moll n g)) atTop (𝓝 (form S φ f g)) := by
  obtain ⟨A,hA⟩ := (hS.cthickening (r := 1)).exists_bound_of_continuousOn hφ.continuousOn
  have hφ' (n : ℕ) (x : Pt) (hx : x ∈ S) : |moll n φ x| ≤ A := by
    rw [moll_eq]
    apply k_bound
    intro y hy
    apply hA
    apply mem_cthickening_of_dist_le _ _ _ _ hx
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    linarith [k_rad hy]
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms,hms,hm⟩ := ((grad_measure hS hf).comp hns).exists_seq_tendsto_ae
  obtain ⟨ls,hls,hl⟩ := ((grad_measure hS hg).comp
    (hns.comp hms.tendsto_atTop)).exists_seq_tendsto_ae
  let σ := ns ∘ ms ∘ ls
  have hσ := hns.comp (hms.tendsto_atTop.comp hls.tendsto_atTop)
  refine ⟨ms ∘ ls,?_⟩
  change Tendsto (fun n => form S (moll (σ n) φ) (moll (σ n) f) (moll (σ n) g))
    atTop (𝓝 (form S φ f g))
  unfold form
  apply tendsto_integral_of_dominated_convergence (fun _ => A * (2 * (C:ℝ) * D))
  · exact fun n => (test_meas (moll_smooth hφ _).continuous _ _).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact test_norm (moll_lip hf _) (moll_lip hg _) (hφ' _ x hx)
  · filter_upwards [hm,hl] with x hx hy
    have hh := hx.comp hls.tendsto_atTop
    exact ((moll_lim hφ x).comp hσ).mul
      ((hh.fst_nhds.mul hy.snd_nhds).sub (hh.snd_nhds.mul hy.fst_nhds))

end
end BLBC.Sweep.Jacobian.Manuscript
