import BLBC.Section9.Original

/-! Pages 21 and 24. Test against every measurable centre event, retaining
the conditioning on q throughout the removal of the gap factor. -/
namespace BLBC.Sweep.Layers.Paper
open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open Local Second
noncomputable section
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 900000

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {Q : Set Pt} {π : ProbabilityMeasure Process}

omit [NullSingletonClass ξ] in
/-- Equation (11.1) in integral form. F can depend on the centre as
well as the two marks, including the two velocities. -/
theorem equation_11_1 (hQ : MeasurableSet Q) (ha : Local.average π = target Q (pairLaw ξ κ))
    {F : EndpointTest} (hf : Measurable F) :
    (∫⁻ ω, ∫⁻ d, onDetails F ω.1 d ∂component π ω ∂(π : Measure Process)) =
      ∫⁻ q, mean ξ κ (onData F) q ∂Local.centers Q := by
  have he (d : PairData) :
      (∫⁻ z, onView F (assemble (d,z)) ∂(uniform : Measure Pt)) = onData F d := by
    change (∫⁻ _z, onData F d ∂(uniform : Measure Pt)) = _
    simp
  have h := localMean_integral π hf
  rw [ha,target_integral (onView_meas hf)] at h
  simp_rw [he] at h
  rw [mean_over (onData_meas hf) hQ] at h
  refine Eq.trans (lintegral_congr_ae ?_) h
  filter_upwards [same_center π] with ω hω
  exact (localMean_eq hω hf).symm

theorem restricted_mean (hQ : MeasurableSet Q) (ha : Local.average π = target Q (pairLaw ξ κ))
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) {S : Set Pt} (hs : MeasurableSet S) :
    ((π : Measure Process).restrict (Prod.fst ⁻¹' S)).bind (componentPairs π) =
      Local.centers Q S • gapProduct ξ (intensityScale ξ) := by
  ext V hv
  let f := V.indicator (fun _ : Pt => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hv
  let F : EndpointTest := fun z => S.indicator (fun _ => f (z.2.1.1,z.2.2.1)) z.1
  have hF : Measurable F := by
    have h : F = (Prod.fst ⁻¹' S).indicator (fun z => f (z.2.1.1,z.2.2.1)) := by
      ext z
      by_cases hz : z.1 ∈ S <;> simp [F,hz]
    rw [h]
    exact (hf.comp (by fun_prop)).indicator (measurable_fst hs)
  have he (ω : Process) :
      (∫⁻ d, onDetails F ω.1 d ∂component π ω) =
        (Prod.fst ⁻¹' S).indicator (fun w => componentPairs π w V) ω := by
    by_cases hz : ω.1 ∈ S
    · rw [indicator_of_mem (show ω ∈ Prod.fst ⁻¹' S from hz),componentPairs,pairCount,
        ← lintegral_indicator_one hv,lintegral_map (f := V.indicator 1) hf pairAbscissas_cont.measurable]
      apply lintegral_congr
      intro d
      simp only [onDetails,F,indicator_of_mem hz]
      rfl
    · simp [onDetails,F,hz]
  have hd (q : Pt) :
      mean ξ κ (onData F) q = S.indicator (fun _ => gapProduct ξ (intensityScale ξ) V) q := by
    by_cases hz : q ∈ S
    · rw [indicator_of_mem hz,← lintegral_indicator_one hv]
      refine Eq.trans ?_ (mean_positions hξ κ hf q)
      unfold mean
      apply lintegral_congr
      intro d
      simp only [pairDensity,onData,F,indicator_of_mem hz]
      rfl
    · simp [mean,pairDensity,onData,F,hz]
  have h := equation_11_1 hQ ha hF
  simp_rw [he,hd] at h
  rw [lintegral_indicator (measurable_fst hs),lintegral_indicator hs,
    setLIntegral_const,mul_comm] at h
  rw [Measure.bind_apply hv (componentPairs_meas π).aemeasurable,smul_apply,smul_eq_mul]
  exact h

/-- Equation (11.6). Integrate over any centre event, including null
events. The symmetric measure is the weighted tensor square of the
component base measure by symmetric_gap. -/
theorem equation_11_6 (hQ : MeasurableSet Q) (ha : Local.average π = target Q (pairLaw ξ κ))
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) {S : Set Pt} (hs : MeasurableSet S) :
    ((π : Measure Process).restrict (Prod.fst ⁻¹' S)).bind
      (fun ω => symmetric (componentPairs π ω)) =
      Local.centers Q S • (intensityScale ξ • ξ.prod ξ) := by
  rw [symmetric_bind (componentPairs_meas π), restricted_mean hQ ha hξ hs,
    ← symmetric_gap ξ (intensityScale ξ)]
  simp only [symmetric,divided,withDensity_smul_measure,Measure.map_smul _ measurable_swap.aemeasurable,
    smul_add]

end
end BLBC.Sweep.Layers.Paper

#print axioms BLBC.Sweep.Layers.Paper.equation_11_1
#print axioms BLBC.Sweep.Layers.Paper.restricted_mean
#print axioms BLBC.Sweep.Layers.Paper.equation_11_6
