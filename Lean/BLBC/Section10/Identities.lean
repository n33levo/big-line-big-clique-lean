import BLBC.Section10.Polynomial

/-!
# The third equation and the scalar differential identities
-/
namespace BLBC.Sweep.Fields
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Layers Second ProbabilityTheory

open scoped ContDiff
variable {ξ : Measure ℝ} {S : Set ℝ} {U V G H : Row}
  {x u v a c y : ℝ} {n : ℕ}
variable {P Q R T : ℝ → ℝ}

def Identities (n : ℕ) (P Q R T : ℝ → ℝ) :=
  ∀ y ∈ inner n, deriv (deriv P) y = 2*deriv T y ∧ deriv (deriv Q) y = 0 ∧
    deriv (deriv R) y = 0 ∧ deriv (deriv T) y = 0 ∧ deriv (deriv (deriv P)) y = 0


end
end BLBC.Sweep.Fields
