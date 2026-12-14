import BLBC.Section8.Deficit

/-!
# The positive deficit in a square is bounded by the band charges
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


def bill (P : Finset Pt) (K p R B Δ : ℕ) (q : Pt) :=
  ∑ i ∈ P, ∑ r ∈ tags (divisions P K) p, charge P K p R B Δ i r q

def deficit (K R B : ℕ) (ε : ℝ) (f : C(Ends,ℝ)) (ω : Process) :=
  max (readBlock K R (allTest f) ω - readBlock 0 (R+2*K) (paid f B ε) ω) 0

variable {P : Finset Pt} {D : SimpleGraph Pt} {L t Δ B p K : ℕ}
  {ε : ℝ} {f : C(Ends,ℝ)} {π : ProbabilityMeasure Process}


end
end BLBC.Sweep.Local
