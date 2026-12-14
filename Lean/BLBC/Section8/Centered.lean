import BLBC.Section8.Squares

/-!
# Centered rectangle tests have vanishing second moment
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

def squareTest (S : Set ℝ) (a : ℝ) (Y : Measure Pt) :=
  Y.real (S ×ˢ S) - (2*a) * Y.real (S ×ˢ Set.univ) +
    a^2 * Y.real (Set.univ ×ˢ Set.univ)


variable {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
  {Y : Ω → Measure Pt} {ξ : Measure ℝ} [IsProbabilityMeasure ξ] {b : ℝ≥0∞}


def ProductForm (Y : Measure Pt) : Prop :=
  ∃ (μ : Measure ℝ) (c : ℝ≥0∞), IsFiniteMeasure μ ∧ Y = c • μ.prod μ


end
end BLBC.Sweep.Local
