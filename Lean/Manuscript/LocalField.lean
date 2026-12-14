import Manuscript.Strip
import Manuscript.L2

/-! Page 32. The actual smoothed fields converge strongly on a fixed
strip, where the range of matrix fields in L² is closed. -/
namespace BLBC.Sweep.Fields.Manuscript
open Classical MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000
open Layers Second ProbabilityTheory

variable {ξ : Measure ℝ} {f w : Pt → Pt} {x y u v a b c d r M : ℝ}

lemma inner_unit {k : ℕ} (h : y ∈ inner k) : y ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith [h.1,radius_pos k],by linarith [h.2,radius_pos k]⟩

lemma radius_anti : Antitone radius := by
  intro k n h
  unfold radius
  gcongr

lemma inner_increasing : Monotone inner := by
  intro k n h z hz
  have := radius_anti h
  exact ⟨by linarith [hz.1],by linarith [hz.2]⟩

lemma smooth_bound {k n : ℕ} (h : BoundedAt w (radius k) M x)
    (hy : y ∈ inner k) (hk : k ≤ n) : ‖smooth w n x y‖ ≤ M := by
  have h₁ : ∀ᵐ t ∂(volume : Measure ℝ), ‖term w n x y t‖ ≤ weight n t * M := by
    filter_upwards [(Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving.ae h]
      with t ht
    by_cases he : weight n t = 0
    · simp [term,he]
    have hn := radius_anti hk
    obtain ⟨hl,hu⟩ := abs_lt.mp (weight_radius he)
    have h' : y-t ∈ Strip (radius k) :=
      ⟨by linarith [hy.1,radius_pos k],by linarith [hy.2,radius_pos k]⟩
    have h'' : y-t ∈ Strip (radius n) :=
      ⟨by linarith [h'.1],by linarith [h'.2]⟩
    have hw : 0 ≤ weight n t := (bump n).nonneg_normed t
    rw [term,trunc,Set.indicator_of_mem h'',norm_smul,Real.norm_eq_abs,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (ht h') hw
  rw [smooth_eq]
  apply (norm_integral_le_of_norm_le ((bump n).integrable_normed.mul_const M) h₁).trans
  rw [integral_mul_const,ContDiffBump.integral_normed,one_mul]


end
end BLBC.Sweep.Fields.Manuscript
