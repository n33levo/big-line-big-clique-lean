import BLBC.Section10.Test

/-!
# Affine dependence survives smoothing for all sufficiently small slopes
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


def Balance (u v x : ℝ) (G : ℝ → ℝ → ℝ) (c : ℝ) :=
  (v-u)*G x c = (v-x)*G u c + (x-u)*G v c


def intercept (u v s t : ℝ) := (v*s-u*t)/(v-u)
def gradient (u v s t : ℝ) := (t-s)/(v-u)

lemma interpolate {G : ℝ → ℝ → ℝ} (hne : u ≠ v) (h : Balance u v x G c) :
    G x c = intercept u v (G u c) (G v c) + x * gradient u v (G u c) (G v c) := by
  have hd := sub_ne_zero.mpr hne.symm
  unfold Balance at h
  unfold intercept gradient
  field_simp
  linarith

def Row := ℝ → ℝ → ℝ

def Respects (S : Set ℝ) (n : ℕ) (U V : Row) :=
  (∀ x ∈ S, ContDiff ℝ ∞ (U x) ∧ ContDiff ℝ ∞ (V x)) ∧
  ∀ u ∈ S, ∀ v ∈ S, ∀ x ∈ S, ∀ a ∈ inner n, ∀ c ∈ slopes n,
    Balance u v x (fun z t => V z (a+t*z)-t*U z (a+t*z)) c

def firstPart (w : Pt → Pt) (n : ℕ) : Row := fun x y => (smooth w n x y).1
def secondPart (w : Pt → Pt) (n : ℕ) : Row := fun x y => (smooth w n x y).2


end
end BLBC.Sweep.Fields
