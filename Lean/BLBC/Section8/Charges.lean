import BLBC.Section8.Payment

/-!
# Expected cost per unit area of the finite localization

A fixed representative is charged with probability at most the
area of the enlarged square divided by n² times the sampling area.
There are at most 3 n² (p+1) / K representatives for n ≥ K.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


variable {P : Finset Pt} {Q : Set Pt} {K p R B Δ : ℕ}
  {m : ProbabilityMeasure Pt}

def expense (Q : Set Pt) (p B Δ : ℕ) := (3:ℝ) * ((p:ℝ)+1) * (volume Q).toReal⁻¹ *
  (B * ((Δ:ℝ)+1))

def price (Q : Set Pt) (K p R B Δ : ℕ) :=
  ((R:ℝ)+2*K)^2 * (expense Q p B Δ / K)


end
end BLBC.Sweep.Local
