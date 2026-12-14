import Manuscript.Jacobian
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! Passage from distributional testing to weak-star testing on page 11. -/
namespace BLBC.Sweep.Jacobian.Paper
open MeasureTheory Filter Topology Set Metric Manuscript
open scoped NNReal ENNReal ContDiff
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 3200
variable {f g φ : Pt → ℝ} {C D K : ℝ≥0} {F G : ℕ → Pt → ℝ}
attribute [local instance] haar


lemma estimate {a b u : Pt → ℝ} (ha : Integrable a) (hb : Integrable b)
    (hu : Measurable u) (h : ∀ x, ‖u x‖ ≤ C) :
    dist (∫ x, a x * u x) (∫ x, b x * u x) ≤ (∫ x, ‖a x - b x‖) * C := by
  rw [dist_eq_norm, ← integral_sub (ha.mul_bdd hu.aestronglyMeasurable (.of_forall h))
    (hb.mul_bdd hu.aestronglyMeasurable (.of_forall h)), ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((ha.sub hb).norm.mul_const _) (.of_forall fun x => ?_)
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

lemma extend (hm : ∀ n, Measurable (G n)) (hm' : Measurable g)
    (hG : ∀ n x, ‖G n x‖ ≤ C) (hg : ∀ x, ‖g x‖ ≤ C)
    (h : ∀ a : Pt → ℝ, HasCompactSupport a → ContDiff ℝ ∞ a →
      Tendsto (fun n => ∫ x, a x * G n x) atTop (𝓝 (∫ x, a x * g x)))
    {a : Pt → ℝ} (ha : Integrable a) :
    Tendsto (fun n => ∫ x, a x * G n x) atTop (𝓝 (∫ x, a x * g x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (2 * C + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨b,hs,hb,he⟩ := MemLp.exist_eLpNorm_sub_le (by norm_num) le_rfl
    (memLp_one_iff_integrable.mpr ha) hd
  have hi := hb.continuous.integrable_of_hasCompactSupport (μ := volume) hs
  have hmab := (ha.sub hi).aestronglyMeasurable
  have hd' : (∫ x, ‖a x - b x‖) ≤ δ := by
    change (∫ x, ‖(a - b) x‖) ≤ δ
    rw [integral_norm_eq_lintegral_eNorm hmab, ← eLpNorm_one_eq_lintegral_eNorm hmab]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans (ENNReal.toReal_ofReal hd.le).le
  filter_upwards [Metric.tendsto_nhds.mp (h b hs hb) δ hd] with n hn
  refine (dist_triangle4 _ (∫ x, b x * G n x) (∫ x, b x * g x) _).trans_lt ?_
  rw [dist_comm (∫ x, b x * g x) (∫ x, a x * g x)]
  have e := mul_le_mul_of_nonneg_right hd' C.coe_nonneg
  have eq : δ * (2 * C + 1) = ε := div_mul_cancel₀ _ (by positivity : 2 * (C:ℝ) + 1 ≠ 0)
  exact (add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt ((estimate ha hi (hm n) (hG n)).trans e) hn)
    ((estimate ha hi hm' hg).trans e)).trans_eq (by linarith only [eq])

def coord (b : Bool) (f : Pt → ℝ) (x : Pt) : ℝ :=
  if b then (partials f x).1 else (partials f x).2

lemma coord_meas (b : Bool) (f : Pt → ℝ) : Measurable (coord b f) := by
  cases b
  · exact (partials_measurable f).snd
  · exact (partials_measurable f).fst

lemma coord_bd (b : Bool) (hf : LipschitzWith C f) (x : Pt) : ‖coord b f x‖ ≤ C := by
  rw [Real.norm_eq_abs]
  cases b
  · exact (partials_bound hf x).2
  · exact (partials_bound hf x).1

lemma coord_off (b : Bool) {x : Pt} (hx : x ∉ tsupport φ) : coord b φ x = 0 := by
  simp [coord,partials,fderiv_of_notMem_tsupport ℝ hx]

lemma coord_int (b : Bool) (hφ : LipschitzWith K φ) (hs : HasCompactSupport φ) :
    Integrable (coord b φ) := by
  have h : Integrable ((tsupport φ).indicator (coord b φ)) :=
    IntegrableOn.integrable_indicator
      ((integrableOn_const (C := (K:ℝ)) hs.measure_lt_top.ne).mono' (coord_meas b φ).aestronglyMeasurable
        (.of_forall (coord_bd b hφ))) (isClosed_tsupport _).measurableSet
  exact h.congr (.of_forall fun x => by
    by_cases hx : x ∈ tsupport φ
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, coord_off b hx])

def transverse (b : Bool) : Pt →L[ℝ] ℝ :=
  if b then ContinuousLinearMap.snd ℝ ℝ ℝ else -ContinuousLinearMap.fst ℝ ℝ ℝ

lemma det_transverse (b : Bool) (f : Pt → ℝ) (x : Pt) :
    det2 (partials f x) (partials (transverse b) x) = coord b f x := by
  simp only [det2,partials,(transverse b).hasFDerivAt.fderiv]
  cases b <;> simp [coord,partials,transverse]

lemma ibp (b : Bool) (hφ : LipschitzWith K φ) (hs : HasCompactSupport φ)
    (hf : LipschitzWith C f) :
    (∫ x, φ x * coord b f x) = - ∫ x, f x * coord b φ x := by
  simpa only [pairing,det_transverse] using
    lipschitz_divergence hφ hs hf (transverse b).lipschitzWith

end
end BLBC.Sweep.Jacobian.Paper
