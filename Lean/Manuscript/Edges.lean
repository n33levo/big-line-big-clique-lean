import Manuscript.Telescope
import Manuscript.Derivative

/-! Rectangular spatial averages of the integrated derivatives.
The long side of each rectangle is one edge of the rational grid.
The short side tends to infinity and is negligible on the long scale. -/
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


def gradient (π : ProbabilityMeasure Process) (i : Test) (b : Bool) :=
  (π : Measure Process)[cellDerivative i b | invariant shift]


end
end BLBC.Sweep.Local.Manuscript
