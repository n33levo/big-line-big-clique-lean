import Manuscript.Flux

/-! Discrete boundary formula for the integrated weak gradients. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

open Spatial
variable {ω : Process} {i : Test} {b : Bool} {g : Grid} {a r : ℕ}

def along (b : Bool) (a r : ℕ) := if b then a else r
def across (b : Bool) (a r : ℕ) := if b then r else a


def secant (i : Test) (b : Bool) (g : Grid) (a : ℕ) (ω : Process) :=
  (a:ℝ)⁻¹ * (U i ω (vector (g + a • axisDir b)) - U i ω (vector g))


end
end BLBC.Sweep.Local.Manuscript
