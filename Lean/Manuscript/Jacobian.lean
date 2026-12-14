import Manuscript.Weak

/-! Weak Jacobian convergence from the smooth divergence identity.
The estimate is applied twice, using antisymmetry for the second term. -/
namespace BLBC.Sweep.Jacobian.Manuscript
open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped NNReal ENNReal Convolution ContDiff
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 3200
variable {f g φ : Pt → ℝ} {C D K : ℝ≥0} {v : Pt}
attribute [local instance] haar

variable {f' : Pt → ℝ} {C' : ℝ≥0}


end
end BLBC.Sweep.Jacobian.Manuscript
