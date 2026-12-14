import Manuscript.Targets
import Paper.First
import Paper.Linear
import Paper.Euclidean
import Paper.Coefficients
import Submission.Field
import Paper.Jacobian
import Paper.Paid
import Paper.LocalLimit

/-! Put the implicit parameters in the order used by the original callers. -/
namespace BLBC.Sweep.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 3000
variable {p : ℕ} {r : ℕ × ℕ}

open Manuscript.First
variable {B t Δ L : ℕ}

theorem rank_comparison (hB : ThmBound L t Δ B) (hb : 0 < B)
    {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    {μ η : FiniteMeasure PairMark}
    (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 μ))
    (hη : Tendsto (fun n => H (A n)) atTop (𝓝 η)) :
    (μ : Measure PairMark) ≤ (B:ℝ≥0) • (η : Measure PairMark) :=
  lemma_5_2 hB hb ha hn hμ hη

end
end BLBC.Sweep.Paper
