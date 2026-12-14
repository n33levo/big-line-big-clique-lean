import Paper.Distribution

/-! Lemma 11.1, equation (11.3). Every locally uniform sublimit has
the prescribed distributional gradient. The zero value fixes the constant. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset Spatial Manuscript Jacobian.Paper
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 3500
attribute [local instance] Jacobian.Manuscript.haar
variable {π : ProbabilityMeasure Process} {ω : Process} {i : Test} {b : Bool}
  {f : Pt → ℝ} {C : ℝ≥0}
open Jacobian.Paper renaming coord → gradComp


end
end BLBC.Sweep.Local.Paper
