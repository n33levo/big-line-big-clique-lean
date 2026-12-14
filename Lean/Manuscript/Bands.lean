import Manuscript.RankTests
import BLBC.Section8.Scores

/-! Freeze a continuous abscissa test in each partner interval.
The weighted estimate is applied on each interval in slope order. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

variable {P : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {ε : ℝ} {f : C(Ends,ℝ)}

open BLBC.Sweep.Manuscript.First

def coeff (P : Finset Pt) (f : C(Ends,ℝ)) (B : ℕ) (ε : ℝ) (l : Index) :=
  f (abscissas l) - owed P f B ε l


end
end BLBC.Sweep.Local.Manuscript
