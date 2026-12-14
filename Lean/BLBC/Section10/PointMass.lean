import BLBC.Section10.Shear

/-!
# Two transverse equations force a deterministic velocity
-/
namespace BLBC.Sweep.Fields
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Layers Second ProbabilityTheory

variable {ξ : Measure ℝ} {κ : VelocityKernel} [IsMarkovKernel κ]
  {f w : Pt → Pt} {x y a b c : ℝ}

def velocity (κ : VelocityKernel) (p : Pt) : Pt := ∫ w, w ∂κ p


lemma transverse_unique {v w : Pt} (h : a ≠ b)
    (ha : transverse a v = transverse a w) (hb : transverse b v = transverse b w) : v = w := by
  unfold transverse at ha hb
  have he : v.1 = w.1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (a-b)*(v.1-w.1) = 0 by linarith)).resolve_left (sub_ne_zero.mpr h))
  rw [he] at ha
  exact Prod.ext he (by linarith)


def PointMass (κ : VelocityKernel) (x : ℝ) :=
  ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Ioo (0:ℝ) 1 → ∀ᵐ w ∂κ (x,y), w = velocity κ (x,y)

def Column (f w : Pt → Pt) (x : ℝ) :=
  x ∈ Icc (0:ℝ) 1 ∧
  ∀ᵐ p ∂(volume : Measure Pt), p ∈ domain →
    transverse p.2 (w (x,line p x)) = lineHeight (f p) x


end
end BLBC.Sweep.Fields
