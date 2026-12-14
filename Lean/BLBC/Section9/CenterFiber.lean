import BLBC.Section9.ComponentLine

/-!
# The conditional environment has the same center
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

open Spatial ProbabilityTheory

lemma same_center (π : ProbabilityMeasure Process) :
    ∀ᵐ ω ∂(π : Measure Process), ∀ᵐ w ∂environment π ω, ω.1 = w.1 := by
  have hi : Measurable[invariant shift] (fun w : Process => w.1) :=
    invariant_meas measurable_fst (fun _ _ => rfl)
  have hu := invariant_le shift
  let μ := (π : Measure Process)
  let m := (invariant shift).prod (inferInstance : MeasurableSpace Process)
  have h : MeasurableSet[m] {p : Process × Process | p.1.1 = p.2.1} := by
    have h₁ : Measurable[m] (fun p : Process × Process => p.1.1) :=
      hi.comp (show Measurable[m, invariant shift] Prod.fst from measurable_fst)
    have h₂ : Measurable[m] (fun p : Process × Process => p.2.1) :=
      measurable_fst.comp (show Measurable[m] Prod.snd from measurable_snd)
    exact measurableSet_eq_fun h₁ h₂
  have hm : Measurable[_,m] (Function.diag (α := Process)) :=
    (measurable_id'' hu).prodMk measurable_id
  have ht : ∀ᵐ p ∂μ.trim hu ⊗ₘ condExpKernel μ (invariant shift), p.1.1 = p.2.1 := by
    rw [compProd_trim_condExpKernel hu]
    exact (ae_map_iff hm.aemeasurable h).mpr (ae_of_all _ fun _ => rfl)
  exact ae_of_ae_trim hu (Measure.ae_ae_of_ae_compProd ht)

abbrev TwoMarks := CompactMark × CompactMark
abbrev EndpointTest := Pt × TwoMarks → ℝ≥0∞

def onView (F : EndpointTest) (v : View) := F (v.1,v.2.2)
def onDetails (F : EndpointTest) (q : Pt) (d : Details) := F (q,d.1,d.2.1)
def onData (F : EndpointTest) (p : PairData) := F (p.1,compactify p.2.1,compactify p.2.2)
def localMean (π : ProbabilityMeasure Process) (F : EndpointTest) (ω : Process) :=
  ∫⁻ w, observe (onView F) w ∂environment π ω

variable {π : ProbabilityMeasure Process} {F : EndpointTest}

lemma onView_meas (hf : Measurable F) : Measurable (onView F) :=
  hf.comp (measurable_fst.prodMk measurable_snd.snd)

lemma onDetails_meas (hf : Measurable F) (q : Pt) : Measurable (onDetails F q) :=
  hf.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd.fst))

lemma localMean_meas (π : ProbabilityMeasure Process) (hf : Measurable F) :
    Measurable (localMean π F) :=
  (Measure.measurable_lintegral (observe_meas (onView_meas hf))).comp (environment_meas π)

lemma localMean_eq {ω : Process} (he : ∀ᵐ w ∂environment π ω, ω.1 = w.1)
    (hf : Measurable F) :
    localMean π F ω = ∫⁻ d, onDetails F ω.1 d ∂component π ω := by
  rw [component,Measure.lintegral_bind listMeasure_meas.aemeasurable
    (onDetails_meas hf _).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [he] with w h
  rw [list_lintegral,h]
  rfl

lemma localMean_integral (π : ProbabilityMeasure Process) (hf : Measurable F) :
    (∫⁻ ω, localMean π F ω ∂(π : Measure Process)) = ∫⁻ z, onView F z ∂Local.average π := by
  rw [average_lintegral _ (onView_meas hf)]
  conv_rhs => rw [← environment_total π]
  exact (Measure.lintegral_bind (environment_meas π).aemeasurable
    (observe_meas (onView_meas hf)).aemeasurable).symm

end
end BLBC.Sweep.Layers

