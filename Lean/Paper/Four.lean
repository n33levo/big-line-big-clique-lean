import Paper.Span
import Paper.Differentiation

/-! The four slope equations at zero on p. 32 as consequences of three
successive strong derivatives in L²(ξ). -/
namespace BLBC.Sweep.Fields.Paper
open Classical MeasureTheory Filter Topology Set Metric Second Manuscript
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 3200
variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {f w : Pt → Pt} {n : ℕ} {a c : ℝ}


def atZero (ξ : Measure ℝ) (G : Row) := ∃ p, ∀ᵐ x ∂ξ, G x 0 = line p x


end
end BLBC.Sweep.Fields.Paper
