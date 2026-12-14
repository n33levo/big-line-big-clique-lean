import Paper.Display.Conditional
import BLBC.Section9.TransferLaw

/-! Section 13. Recover the transverse probability from the conditional
endpoint measure. Divide by the Jacobian, add the transpose and take the
first marginal. This construction is measurable on the invariant σ-field. -/
namespace BLBC.Sweep.Layers.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Local Second Spatial ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1400000

def readPair (ξ : Measure ℝ) (z : View) := projected ξ (z.1,z.2.2)
def removeJac (ξ : Measure ℝ) (p : Pt × Pt) := (Second.jac ξ (p.1.1,p.2.1))⁻¹

def dividedPair (ξ : Measure ℝ) (π : ProbabilityMeasure Process) (ω : Process) :=
  (((environment π ω).bind observed).map (readPair ξ)).withDensity (removeJac ξ)

def inferred (ξ : Measure ℝ) (π : ProbabilityMeasure Process) (ω : Process) : Measure Pt :=
  (dividedPair ξ π ω + (dividedPair ξ π ω).map Prod.swap).fst

def single (f : Pt → ℝ≥0∞) : PairTest := fun z => f z.2.1

lemma marginal (ξ : Measure ℝ) (π : ProbabilityMeasure Process) (ω : Process)
    {f : Pt → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂inferred ξ π ω) = localMean π (weighted ξ (single f)) ω := by
  have h₁ : Measurable (readPair ξ) := by
    unfold readPair projected project inverse unpack transverse
    fun_prop
  have h₂ : Measurable (removeJac ξ) :=
    ((jac_meas ξ).comp (measurable_fst.fst.prodMk measurable_snd.fst)).inv
  have ht : Measurable (fun p : Pt × Pt => f p.1 + f p.2) :=
    (hf.comp measurable_fst).add (hf.comp measurable_snd)
  have hm := onView_meas (weighted_meas ξ
    (show Measurable (single f) from hf.comp measurable_snd.fst))
  rw [inferred,Measure.fst,lintegral_map hf measurable_fst,lintegral_add_measure,
    lintegral_map (f := fun p : Pt × Pt => f p.1) (hf.comp measurable_fst) measurable_swap]
  change (∫⁻ p, f p.1 ∂dividedPair ξ π ω) + (∫⁻ p, f p.2 ∂dividedPair ξ π ω) = _
  rw [← lintegral_add_left (show Measurable (fun p : Pt × Pt => f p.1) from hf.comp measurable_fst),dividedPair,
    lintegral_withDensity_eq_lintegral_mul _ h₂ ht,lintegral_map (f := removeJac ξ * fun p : Pt × Pt => f p.1 + f p.2) (h₂.mul ht) h₁]
  change (∫⁻ z, onView (weighted ξ (single f)) z ∂(environment π ω).bind observed) = _
  rw [Measure.lintegral_bind observed_meas.aemeasurable hm.aemeasurable]
  apply lintegral_congr
  intro w
  rw [observed,lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun _ _ => lintegral_dirac _ _

lemma inferred_meas (ξ : Measure ℝ) (π : ProbabilityMeasure Process) :
    Measurable[invariant shift] (inferred ξ π) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hs : Measurable (S.indicator (1 : Pt → ℝ≥0∞)) := measurable_const.indicator hS
  have hF : Measurable (single (S.indicator 1)) := hs.comp measurable_snd.fst
  simp_rw [← lintegral_indicator_one hS, marginal ξ π _ hs]
  exact (Measure.measurable_lintegral (observe_meas (onView_meas (weighted_meas ξ hF)))).comp
    (environment_invariant π)

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {Q : Set Pt} {π : ProbabilityMeasure Process}

lemma inferred_model (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1)
    {ω : Process} {a : Pt} (hω : ∀ᵐ w ∂environment π ω, ω.1 = w.1)
    (hp : pairCount (component π ω) = gapProduct ξ (intensityScale ξ))
    (hm : Matches ξ π ω a) :
    inferred ξ π ω = model ξ a := by
  ext S hS
  have hs : Measurable (S.indicator (1 : Pt → ℝ≥0∞)) := measurable_const.indicator hS
  have hF : Measurable (single (S.indicator 1)) := hs.comp measurable_snd.fst
  rw [← lintegral_indicator_one hS,marginal ξ π ω hs,graph_mean hξ hω hp hm hF,iid]
  change (∫⁻ p : Pt × Pt, S.indicator 1 p.1 ∂(model ξ a).prod (model ξ a)) = _
  rw [MeasureTheory.lintegral_prod (f := fun p : Pt × Pt => S.indicator 1 p.1)
    (hs.comp measurable_fst).aemeasurable]
  simp [lintegral_indicator_one hS]

lemma inferred_ae (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1)
    (hp : ∀ᵐ ω ∂(π : Measure Process), pairCount (component π ω) = gapProduct ξ (intensityScale ξ)
      ∧ OnLine ξ ω (component π ω)) :
    ∀ᵐ ω ∂(π : Measure Process), IsProbabilityMeasure (inferred ξ π ω) ∧
      (inferred ξ π ω).fst = ξ ∧ ∃ a, inferred ξ π ω = model ξ a := by
  filter_upwards [hp,same_center π] with ω h hω
  obtain ⟨a,hm⟩ := h.2
  rw [inferred_model hξ hω h.1 hm]
  exact ⟨inferInstance,model_fst _ _,a,rfl⟩

end
end BLBC.Sweep.Layers.AsWritten
