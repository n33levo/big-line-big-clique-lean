import BLBC.Section8.InvariantGradient

/-!
# Lemma 8.3 for the same process and common averaging scales
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Second ProbabilityTheory

variable {L t Δ B : ℕ} {Q : Set Pt} {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt}
  {v : ℕ → Pt → Pt} {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {μ : ProbabilityMeasure Label} {δ : ℝ}

def gradients (ξ : Measure ℝ) (i : Test) := inverse ξ (lineMoment ξ (test i))


end
end BLBC.Sweep.Local
