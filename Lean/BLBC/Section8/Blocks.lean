import BLBC.Section8.Bands

/-!
# Sums in integer squares and their integrals on invariant events
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


def region (a R : ℕ) : Set Pt :=
  Set.Ico (a:ℝ) (a+R:ℝ) ×ˢ Set.Ico (a:ℝ) (a+R:ℝ)

def sites (a R : ℕ) : Finset Grid :=
  Finset.Ico (a:ℤ) (a+R:ℤ) ×ˢ Finset.Ico (a:ℤ) (a+R:ℤ)


lemma region_meas (a R : ℕ) : MeasurableSet (region a R) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma region_volume (a R : ℕ) : volume (region a R) = (R:ℝ≥0∞)^2 := by
  simp [region,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,sq]


def readBlock (a R : ℕ) (f : C(Details,ℝ)) (ω : Process) :=
  ∑ h ∈ sites a R, readCell f (shift h ω)

variable {π : ProbabilityMeasure Process}
  (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))


end
end BLBC.Sweep.Local
