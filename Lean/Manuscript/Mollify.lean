import BLBC.Section5.Jacobian
import Manuscript.L2
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace BLBC.Sweep.Jacobian.Manuscript
open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped NNReal ENNReal Convolution ContDiff
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 3200
variable {f g φ : Pt → ℝ} {C D K : ℝ≥0} {v : Pt}
local instance haar : (volume : Measure Pt).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-! §6.2. Smooth all three factors with nonnegative planar bumps.
The kernel has unit integral and shrinking support in the product norm. -/
open Fields

def kernel (n : ℕ) : ContDiffBump (0:Pt) :=
  ⟨radius n / 2,radius n,half_pos (radius_pos n),half_lt_self (radius_pos n)⟩
def k (n : ℕ) := (kernel n).normed volume
def moll (n : ℕ) (f : Pt → ℝ) := k n ⋆[lsmul ℝ ℝ,volume] f

lemma k_int (n) : Integrable (k n) :=
  ((kernel n).contDiff_normed (n := ⊤)).continuous.integrable_of_hasCompactSupport
    (kernel n).hasCompactSupport_normed
lemma k_pos (n y) : 0 ≤ k n y := (kernel n).nonneg_normed _
lemma k_sum (n) : (∫ y, k n y) = 1 := (kernel n).integral_normed
lemma k_rad {n y} (hy : k n y ≠ 0) : ‖y‖ ≤ 1/100 := by
  have h : y ∈ Function.support ((kernel n).normed volume) := hy
  rw [ContDiffBump.support_normed_eq,mem_ball,dist_zero_right] at h
  exact h.le.trans (radius_small n)

lemma moll_smooth (hf : Continuous f) (n) : ContDiff ℝ ∞ (moll n f) :=
  (kernel n).hasCompactSupport_normed.contDiff_convolution_left _ (kernel n).contDiff_normed
    hf.locallyIntegrable
lemma moll_int (hf : Continuous f) (n) (x : Pt) :
    Integrable (fun y => k n y * f (x-y)) :=
  (kernel n).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
    ((kernel n).contDiff_normed (n := ⊤)).continuous hf.locallyIntegrable x

lemma moll_lim (hf : Continuous f) (x : Pt) : Tendsto (fun n => moll n f x) atTop (𝓝 (f x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous (φ := kernel) (μ := volume)
    radius_zero hf x

lemma moll_eq (n) (f : Pt → ℝ) (x : Pt) : moll n f x = ∫ y, k n y * f (x-y) := rfl

lemma k_bound {n} {h : Pt → ℝ} {a : ℝ}
    (hh : ∀ y, k n y ≠ 0 → |h y| ≤ a) : |∫ y, k n y * h y| ≤ a := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((k_int n).mul_const a) (.of_forall fun y => ?_)).trans ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (k_pos _ _)]
    by_cases e : k n y = 0
    · simp [e]
    exact mul_le_mul_of_nonneg_left (hh y e) (k_pos _ _)
  · rw [integral_mul_const,k_sum,one_mul]

lemma moll_lip (hf : LipschitzWith C f) (n) : LipschitzWith C (moll n f) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,moll_eq,moll_eq,← integral_sub (moll_int hf.continuous n x)
    (moll_int hf.continuous n y)]
  simp_rw [← mul_sub]
  apply k_bound
  intro z _
  rw [← Real.dist_eq]
  exact (hf.dist_le_mul _ _).trans_eq (by rw [dist_sub_right])

def inside (φ : Pt → ℝ) := cthickening (1/2) (tsupport φ)

lemma moll_zero (φ : Pt → ℝ) (n) {x} (hx : x ∉ inside φ) : moll n φ x = 0 := by
  rw [moll_eq]
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  by_cases h : k n y = 0
  · simp [h]
  change k n y * φ (x-y) = 0
  rw [mul_eq_zero]
  refine Or.inr (by_contra fun e => hx ?_)
  apply mem_cthickening_of_dist_le _ _ _ _ (subset_tsupport φ e)
  rw [dist_eq_norm,sub_sub_cancel]
  linarith [k_rad h]

lemma moll_supp (φ : Pt → ℝ) (n) : tsupport (moll n φ) ⊆ inside φ := by
  apply closure_minimal _ isClosed_cthickening
  exact fun _ h => by_contra fun e => h (moll_zero _ _ e)

lemma moll_bound {a : ℝ} (hb : ∀ x ∈ neighborhood φ, |f x| ≤ a)
    (n) (x) (hx : x ∈ inside φ) : |moll n f x| ≤ a := by
  rw [moll_eq]
  apply k_bound
  intro y hy
  apply hb
  have h : x-y ∈ cthickening (1/2) (cthickening (1/2) (tsupport φ)) := by
    apply mem_cthickening_of_dist_le _ _ _ _ hx
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    linarith [k_rad hy]
  rw [cthickening_cthickening (by norm_num) (by norm_num),show (1:ℝ)/2 + 1/2 = 1 by norm_num] at h
  exact h

end
end BLBC.Sweep.Jacobian.Manuscript
