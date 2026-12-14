import Manuscript.Edges

/-! Identification of the locally uniform limit by all its weak
gradient averages, followed by Arzelà–Ascoli. -/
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

def G (π : ProbabilityMeasure Process) (i : Test) (ω : Process) : Pt :=
  (gradient π i true ω,gradient π i false ω)


end
end BLBC.Sweep.Local.Manuscript
