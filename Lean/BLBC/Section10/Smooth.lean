import BLBC.Section10.Strip
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Truncated vertical convolution on expanding interior intervals
-/
namespace BLBC.Sweep.Fields
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Layers Second ProbabilityTheory

open ContinuousLinearMap
open scoped Convolution ContDiff
variable {ξ : Measure ℝ} {f w : Pt → Pt} {x y u v a b c d r M : ℝ}
variable {n : ℕ}

def radius (n : ℕ) : ℝ := 1 / ((n:ℝ) + 100)
def inner (n : ℕ) := Ioo (5 * radius n) (1 - 5 * radius n)
def slopes (n : ℕ) := Ioo (-radius n) (radius n)

lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

lemma radius_small (n : ℕ) : radius n ≤ 1/100 := by
  unfold radius
  gcongr
  simp

lemma radius_zero : Tendsto radius atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono
    (fun _ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 100)) tendsto_natCast_atTop_atTop)

lemma eventually_inner (hy : y ∈ Ioo (0:ℝ) 1) : ∀ᶠ n in atTop, y ∈ inner n := by
  filter_upwards [radius_zero.eventually_lt_const (show 0 < y/5 by linarith [hy.1]),
    radius_zero.eventually_lt_const (show 0 < (1-y)/5 by linarith [hy.2])] with n h₁ h₂
  exact ⟨by linarith,by linarith⟩

lemma center_inner (n : ℕ) : (1:ℝ)/2 ∈ inner n :=
  ⟨by linarith [radius_small n],by linarith [radius_small n]⟩

def bump (n : ℕ) : ContDiffBump (0:ℝ) :=
  ⟨radius n / 2,radius n,half_pos (radius_pos n),half_lt_self (radius_pos n)⟩
def weight (n : ℕ) := (bump n).normed volume
def trunc (w : Pt → Pt) (n : ℕ) (x : ℝ) :=
  (Strip (radius n)).indicator (fun y => w (x,y))
def smooth (w : Pt → Pt) (n : ℕ) (x : ℝ) :=
  weight n ⋆[lsmul ℝ ℝ,volume] trunc w n x
def term (w : Pt → Pt) (n : ℕ) (x y t : ℝ) : Pt :=
  weight n t • trunc w n x (y-t)

lemma weight_radius {t : ℝ} (ht : weight n t ≠ 0) : |t| < radius n := by
  have h : t ∈ Function.support ((bump n).normed volume) := ht
  rw [ContDiffBump.support_normed_eq,mem_ball,Real.dist_eq,sub_zero] at h
  exact h

def Ready (f w : Pt → Pt) (x : ℝ) :=
  Column f w x ∧ ∀ n, Integrable (trunc w n x)

theorem ready_ae [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) : ∀ᵐ x ∂ξ, Ready f w x := by
  filter_upwards [hc] with x hx
  refine ⟨hx,fun n => ?_⟩
  obtain ⟨M,hM⟩ := strip_bound hw hc (radius_pos n) (by linarith [radius_small n])
  apply (integrable_indicator_iff (s := Strip (radius n)) measurableSet_Icc).mpr
  exact IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    (hw.comp measurable_prodMk_left).aestronglyMeasurable M
    ((ae_restrict_iff' measurableSet_Icc).mpr (hM x hx))

lemma Ready.smooth (hx : Ready f w x) (n : ℕ) : ContDiff ℝ ∞ (smooth w n x) :=
  (bump n).hasCompactSupport_normed.contDiff_convolution_left _ (bump n).contDiff_normed
    (hx.2 n).locallyIntegrable

lemma Ready.integrable (hx : Ready f w x) (n : ℕ) (y : ℝ) :
    Integrable (term w n x y) :=
  (bump n).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
    ((bump n).contDiff_normed (n := ⊤)).continuous (hx.2 n).locallyIntegrable y

lemma smooth_eq (w : Pt → Pt) (n : ℕ) (x y : ℝ) :
    smooth w n x y = ∫ t, term w n x y t := rfl

end
end BLBC.Sweep.Fields

