import BLBC.Section8.Adjacent

/-!
# Conditional adjacent-pair inequalities in the local limit
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


open BoundedContinuousFunction

variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {L : ℕ} {Q : Set Pt} {π : ProbabilityMeasure Process} {ω : Process}

lemma readCell_cont (hw : validLists ω) (f : C(Details,ℝ)) : ContinuousAt (readCell f) ω := by
  have hv : ∃ k, ω ∉ occupied 0 k := ⟨_,mt (hw 0 _).mp (lt_irrefl _)⟩
  have hs := (stops_open 0 _).eventually_mem ((stops_iff ω 0 _).mpr ⟨hv,rfl⟩)
  apply (continuous_finsetSum (Finset.range (size ω 0))
    (fun k _ => f.continuous.comp (atSlot_cont 0 k).snd)).continuousAt.congr
  filter_upwards [hs] with y hy
  rw [readCell,((stops_iff _ _ _).mp hy).2]
  rfl

lemma side_outcome (hs : ∀ n, ∀ x ∈ A n, x ∈ square) (hl : ∀ n, LineBound (A n) L)
    (hw : validLists ω) (hr : Realized Q A D v ω) (b : Bool) (g : Pt →ᵇ ℝ)
    (hg : ∀ x, 0 ≤ g x) :
    readCell (sideTest b g) ω ≤ (L:ℝ) * readCell (mainTest g) ω := by
  obtain ⟨j,q,_,_,ht,_⟩ := hr
  exact le_of_tendsto_of_tendsto ((readCell_cont hw (sideTest b g)).tendsto.comp ht)
    (((readCell_cont hw (mainTest g)).tendsto.comp ht).const_mul (L:ℝ))
    (.of_forall fun n => side_read (hs _) (hl _) (D (j n)) (v (j n)) (q n) b g hg)

lemma component_ae {p : Process → Prop} (h : ∀ᵐ ω ∂(π : Measure Process), p ω) :
    ∀ᵐ ω ∂(π : Measure Process), ∀ᵐ y ∂environment π ω, p y :=
  Measure.ae_ae_of_ae_bind (environment_meas π).aemeasurable (by rwa [environment_total])

theorem side_limit [IsFiniteMeasure (average π)]
    (hs : ∀ n, ∀ x ∈ A n, x ∈ square) (hl : ∀ n, LineBound (A n) L)
    (hr : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ Realized Q A D v ω) :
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
    (hω.mono fun _ h => side_outcome hs hl h.1 h.2 b g hg)

end
end BLBC.Sweep.Local

