import BLBC.Section9.Original

/-!
# Testing both moments of the same measurable set
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

open ProbabilityTheory

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {Q : Set Pt} {π : ProbabilityMeasure Process}

def momentOne (g : Pt → ℝ≥0∞) (S : Set Pt) : PairTest := fun z =>
  g z.1 * (S ×ˢ (Set.univ : Set Pt)).indicator 1 z.2
def momentTwo (S : Set Pt) : PairTest := fun z => (S ×ˢ S).indicator 1 z.2


end
end BLBC.Sweep.Layers
