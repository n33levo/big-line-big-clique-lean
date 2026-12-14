import Proof.Projections

/-! From the actual spatial inequalities of Lemma 10.1 to the conditional
unit-cell inequalities of Section 11. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1700000


open BoundedContinuousFunction
variable {L : ℕ} {π : ProbabilityMeasure Process} {ω : Process}

lemma drop_location (hc : CellBound ω L) (b : Bool) (g : Pt →ᵇ ℝ)
    (hg : ∀ x, 0 ≤ g x) :
    readCell (sideTest b g) ω ≤ (L:ℝ) * readCell (mainTest g) ω := by
  let f := g.compContinuous (⟨Prod.snd,continuous_snd⟩ : C(Pt × Pt,Pt))
  exact (bound_iff ω 0 b).mp (hc 0 b) f (fun z => hg z.2)

theorem side_limit [IsFiniteMeasure (average π)]
    (hr : ∀ᵐ ω ∂(π : Measure Process), CellBound ω L) :
    ∀ᵐ ω ∂(π : Measure Process), ∀ b,
      (tripleCount (component π ω)).map (branch b) ≤ (L:ℝ≥0) • pairCount (component π ω) := by
  filter_upwards [component_ae hr,component_finite,
    (population_int (π := π)).condExpKernel_ae (m := Spatial.invariant shift)] with ω hω hf hi b
  change Integrable population (environment π ω) at hi
  apply measure_le_tests
  intro g hg _
  rw [tripleCount,pairCount,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,
    NNReal.coe_natCast,Measure.map_map (branch_cont b).measurable tripleAbscissas_cont.measurable,
    integral_map ((branch_cont b).comp tripleAbscissas_cont).measurable.aemeasurable
      g.continuous.aestronglyMeasurable,integral_map pairAbscissas_cont.measurable.aemeasurable
      g.continuous.aestronglyMeasurable,← integral_indicator markedHidden_meas]
  change (∫ z, sideTest b g z ∂(environment π ω).bind listMeasure) ≤
    (L:ℝ) * ∫ z, mainTest g z ∂(environment π ω).bind listMeasure
  rw [bind_integral hi,bind_integral hi,← integral_const_mul]
  exact integral_mono_ae (readCell_int hi _) ((readCell_int hi _).const_mul _)
    (hω.mono fun _ h => drop_location h b g hg)


end
end BLBC.Sweep.Local.AsWritten
