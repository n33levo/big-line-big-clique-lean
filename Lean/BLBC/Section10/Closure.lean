import BLBC.Section10.Integrate
import BLBC.Section10.Convergence

/-!
# One projective field on the entire square by pointwise closure
-/
namespace BLBC.Sweep.Fields
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Layers Second ProbabilityTheory

variable {ξ : Measure ℝ} {f w : Pt → Pt} {x y u v a b c d r M : ℝ}


def evaluations (s : Set Pt) : Mat →ₗ[ℝ] (↥s → Pt) where
  toFun M z := asField M z.val
  map_add' M N := by funext z; simp
  map_smul' r M := by funext z; simp


end
end BLBC.Sweep.Fields
