import BLBC.Section8.Charges

/-!
# Simultaneous comparison of the abscissa measures

Tests take values in [0,1]. Their space is second countable,
so a single conull set works for every continuous test.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


open TopologicalSpace

abbrev Score := {f : C(Ends,ℝ) // ∀ x, f x ∈ Set.Icc (0:ℝ) 1}


def comparison (ν : Measure Details) (B : ℕ) (f : Score) :=
  (∫ z, allTest f.val z ∂ν) ≤ (B:ℝ) * ∫ z, hiddenTest f.val z ∂ν


def xy (x : Ends) : Pt := (x.1,x.2)
def pairAbscissas (z : Details) : Pt := xy (ends z)
def markedHidden := {z : Details | flags z = true}

lemma xy_cont : Continuous xy := by unfold xy; fun_prop
lemma pairAbscissas_cont : Continuous pairAbscissas := xy_cont.comp ends_cont
lemma markedHidden_meas : MeasurableSet markedHidden :=
  flags_cont.measurable (measurableSet_singleton _)

def pairCount (ν : Measure Details) := ν.map pairAbscissas
def hiddenCount (ν : Measure Details) := (ν.restrict markedHidden).map pairAbscissas

instance pairCount_finite (ν : Measure Details) [IsFiniteMeasure ν] :
    IsFiniteMeasure (pairCount ν) := by unfold pairCount; infer_instance

instance hiddenCount_finite (ν : Measure Details) [IsFiniteMeasure ν] :
    IsFiniteMeasure (hiddenCount ν) := by unfold hiddenCount; infer_instance


end
end BLBC.Sweep.Local
