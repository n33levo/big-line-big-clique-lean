import BLBC.Section8.CellIntegral

/-!
# Invariant conditional intensity on the joint mark space

The same random measure supplies all endpoint, hidden and blocker
intensities by projection. Measurability is with respect to the
invariant sigma field of the two integer translations.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Spatial ProbabilityTheory

def environment (π : ProbabilityMeasure Process) (ω : Process) :=
  condExpKernel (π : Measure Process) (invariant shift) ω

def component (π : ProbabilityMeasure Process) (ω : Process) :=
  (environment π ω).bind listMeasure

variable {π : ProbabilityMeasure Process}

lemma environment_invariant (π : ProbabilityMeasure Process) :
    Measurable[invariant shift] (environment π) :=
  (condExpKernel (π : Measure Process) (invariant shift)).measurable

lemma environment_meas (π : ProbabilityMeasure Process) : Measurable (environment π) :=
  (environment_invariant π).mono (invariant_le shift) le_rfl

lemma component_invariant (π : ProbabilityMeasure Process) :
    Measurable[invariant shift] (component π) :=
  (Measure.measurable_bind' listMeasure_meas).comp (environment_invariant π)

lemma component_meas (π : ProbabilityMeasure Process) : Measurable (component π) :=
  (component_invariant π).mono (invariant_le shift) le_rfl

lemma environment_total (π : ProbabilityMeasure Process) :
    (π : Measure Process).bind (environment π) = π := by
  have he := condExpKernel_comp_trim (μ := (π : Measure Process)) (invariant_le shift)
  ext S hs
  rw [Measure.bind_apply hs (environment_meas π).aemeasurable,
    ← lintegral_trim (invariant_le shift)
      (show Measurable[invariant shift] (fun ω => environment π ω S) from
        measurable_condExpKernel hs)]
  have h : ((π : Measure Process).trim (invariant_le shift)).bind (environment π) =
      (π : Measure Process) := he
  rw [← Measure.bind_apply hs (environment_invariant π).aemeasurable,h]

lemma component_total (π : ProbabilityMeasure Process) :
    (π : Measure Process).bind (component π) = (π : Measure Process).bind listMeasure := by
  exact (Measure.bind_bind (environment_meas π).aemeasurable
    listMeasure_meas.aemeasurable).symm.trans (by rw [environment_total])

lemma component_finite [IsFiniteMeasure (average π)] :
    ∀ᵐ ω ∂(π : Measure Process), IsFiniteMeasure (component π ω) := by
  have h := (population_int (π := π)).condExpKernel_ae (m := invariant shift)
  exact h.mono fun _ hi => bind_finite hi

theorem component_condExp [IsFiniteMeasure (average π)] (f : C(Details,ℝ)) :
    (π : Measure Process)[readCell f | invariant shift] =ᵐ[(π : Measure Process)]
      fun ω => ∫ z, f z ∂component π ω := by
  have h := condExp_ae_eq_integral_condExpKernel (invariant_le shift)
    (readCell_int (population_int (π := π)) f)
  refine h.trans ?_
  filter_upwards [(population_int (π := π)).condExpKernel_ae (m := invariant shift)] with ω hω
  exact (bind_integral hω f).symm

end
end BLBC.Sweep.Local

