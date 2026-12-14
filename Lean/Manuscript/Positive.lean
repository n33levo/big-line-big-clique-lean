import Manuscript.MeanWeight
import Manuscript.SpatialTest

/-! Positive part of the finite weighted deficit. The two reciprocal
terms come from the terminal weight and the variation respectively. -/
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

def factor (Q : Set Pt) (p B Δ : ℕ) :=
  ((p:ℝ)+1) * (B * (1+(Δ:ℝ))) * (volume Q).toReal⁻¹ * 4


lemma cost_simplify (Q : Set Pt) (p B Δ : ℕ) (hn : 0 < n) (hr : 0 < R) :
    n * ((p:ℝ)+1) * (B * (1+(Δ:ℝ)) * (cost Q n R + slopeCost Q n R * Real.sqrt 2)) /
      (R:ℝ)^2 = factor Q p B Δ * (1/(n:ℝ) + 2 * Real.sqrt 2 / R) := by
  unfold factor slopeCost cost
  have hr' : (R:ℝ) ≠ 0 := by positivity
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring


end
end BLBC.Sweep.Local.Manuscript
