import BLBC.Section9.Variance

/-!
# The original transverse distribution equals the component graph law
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

open ProbabilityTheory

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {Q : Set Pt} {π : ProbabilityMeasure Process}

variable (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1)
  (hc : (π : Measure Process).map Prod.fst = Local.centers Q) (hQ : MeasurableSet Q)
  (ha : Local.average π = target Q (pairLaw ξ κ))
  (hp : ∀ᵐ ω ∂(π : Measure Process), pairCount (component π ω) = gapProduct ξ (intensityScale ξ)
    ∧ OnLine ξ ω (component π ω))

include hξ hc hQ ha hp

lemma equal_set {S : Set Pt} (hs : MeasurableSet S) :
    ∀ᵐ ω ∂(π : Measure Process), ∀ a, Matches ξ π ω a →
      original ξ κ (inverse ξ ω.1) S = model ξ a S := by
  let g := fun q => original ξ κ (inverse ξ q) S
  have hg : Measurable g :=
    ((Measure.measurable_coe hs).comp (original_meas ξ κ)).comp (by unfold inverse; fun_prop)
  have h₁ := one_meas hg hs
  have h₂ := two_meas hs
  have e₁ := original_average hξ hc hQ ha h₁
  have e₂ := original_average hξ hc hQ ha h₂
  simp_rw [iid_one g hs] at e₁
  simp_rw [iid_two hs] at e₂
  have he : ∀ᵐ ω ∂(π : Measure Process), ∀ a, Matches ξ π ω a →
      localMean π (weighted ξ (momentOne g S)) ω = g ω.1 * model ξ a S ∧
      localMean π (weighted ξ (momentTwo S)) ω = model ξ a S * model ξ a S := by
    filter_upwards [hp,same_center π] with ω h hω
    intro a hm
    rw [graph_mean hξ hω h.1 hm h₁,graph_mean hξ hω h.1 hm h₂,iid_one g hs,iid_two hs]
    exact ⟨rfl,rfl⟩
  have hv := zero_variance (μ := (π : Measure Process)) (g := fun ω => g ω.1)
    (localMean_meas π (weighted_meas ξ h₁)) (localMean_meas π (weighted_meas ξ h₂))
    (hg.comp measurable_fst) (fun _ => prob_le_one) e₁ e₂ (by
      filter_upwards [hp,he] with ω h hω
      obtain ⟨a,hm⟩ := h.2
      exact ⟨_,measure_ne_top _ _,hω a hm⟩)
  filter_upwards [hv,he] with ω h hω
  intro a hm
  exact h _ (measure_ne_top _ _) (hω a hm).1 (hω a hm).2

open MeasurableSpace in
theorem transfer_law :
    ∀ᵐ ω ∂(π : Measure Process), ∃ a, original ξ κ (inverse ξ ω.1) = model ξ a := by
  let C := generateSetAlgebra (countableGeneratingSet Pt)
  have hm : (inferInstance : MeasurableSpace Pt) = generateFrom C := by
    unfold C
    rw [generateFrom_generateSetAlgebra_eq,generateFrom_countableGeneratingSet]
  have hpi : IsPiSystem C := fun _ hs _ ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht
  have hcnt : C.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have hmeas (s : Set Pt) (hs : s ∈ C) : MeasurableSet s := by
    exact hm.ge s (measurableSet_generateFrom hs)
  have hz : ∀ᵐ ω ∂(π : Measure Process), ∀ s ∈ C, ∀ a, Matches ξ π ω a →
      original ξ κ (inverse ξ ω.1) s = model ξ a s :=
    (ae_ball_iff hcnt).mpr (fun s hs => equal_set hξ hc hQ ha hp (hmeas s hs))
  filter_upwards [hz,hp] with ω h hω
  obtain ⟨a,hm'⟩ := hω.2
  exact ⟨a,ext_of_generate_finite C hm hpi (fun s hs => h s hs a hm') (by simp)⟩

end
end BLBC.Sweep.Layers

