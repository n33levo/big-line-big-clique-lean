import BLBC.Section8.Margin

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

lemma score_nonempty : Nonempty Score := ⟨⟨0,fun _ => ⟨le_rfl,zero_le_one⟩⟩⟩

lemma allTest_cont : Continuous allTest := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.prodMk (ends_cont.comp continuous_snd))

lemma hiddenTest_cont : Continuous hiddenTest := by
  have h : hiddenTest = fun f => hiddenTest 1 * allTest f := by
    funext f
    ext x
    simp [hiddenTest,allTest]
  rw [h]
  exact continuous_const.mul allTest_cont

lemma oscillates_exists (f : C(Ends,ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ p : ℕ, 0 < p ∧ oscillates f p ε := by
  have hu := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hu ε he
  obtain ⟨p,hp,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ))).exists
  exact ⟨p,hp,fun _ _ hx => hd (hx.trans h)⟩

def comparison (ν : Measure Details) (B : ℕ) (f : Score) :=
  (∫ z, allTest f.val z ∂ν) ≤ (B:ℝ) * ∫ z, hiddenTest f.val z ∂ν

lemma comparison_closed (ν : Measure Details) [IsFiniteMeasure ν] (B : ℕ) :
    IsClosed {f : Score | comparison ν B f} := by
  have hc := (integral_lip ν (C := ⟨ν.real Set.univ,measureReal_nonneg⟩) le_rfl).continuous
  exact isClosed_le (hc.comp (allTest_cont.comp continuous_subtype_val))
    (continuous_const.mul (hc.comp (hiddenTest_cont.comp continuous_subtype_val)))

lemma paid_integral (ν : Measure Details) [IsFiniteMeasure ν] (B : ℕ)
    (f : C(Ends,ℝ)) (ε : ℝ) :
    (∫ z, paid f B ε z ∂ν) = (B:ℝ) * (∫ z, hiddenTest f z ∂ν) + ν.real Set.univ * ε := by
  have hi : Integrable (⇑(hiddenTest f)) ν :=
    (hiddenTest f).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ z, (B:ℝ) * hiddenTest f z + ε ∂ν) = _
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,smul_eq_mul]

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

theorem comparison_le {ν : Measure Details} [IsFiniteMeasure ν] {B : ℕ}
    (h : ∀ f, comparison ν B f) : pairCount ν ≤ (B:ℝ≥0) • hiddenCount ν := by
  apply measure_le_tests
  intro g hg hg'
  let f : Score := ⟨⟨fun x => g (xy x),g.continuous.comp xy_cont⟩,fun x => ⟨hg _,hg' _⟩⟩
  rw [pairCount,hiddenCount,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,
    NNReal.coe_natCast,integral_map pairAbscissas_cont.measurable.aemeasurable
      g.continuous.aestronglyMeasurable,integral_map pairAbscissas_cont.measurable.aemeasurable
      g.continuous.aestronglyMeasurable,← integral_indicator markedHidden_meas]
  have he : markedHidden.indicator (fun x => g (pairAbscissas x)) = ⇑(hiddenTest f.val) := by
    ext x
    by_cases hx : flags x = true <;> simp [markedHidden,Set.indicator,hiddenTest,f,pairAbscissas,hx]
  rw [he]
  exact h f

theorem simultaneous {π : ProbabilityMeasure Process} [IsFiniteMeasure (average π)] {B : ℕ}
    (h : ∀ f, ∀ᵐ ω ∂(π : Measure Process), comparison (component π ω) B f) :
    ∀ᵐ ω ∂(π : Measure Process),
      pairCount (component π ω) ≤ (B:ℝ≥0) • hiddenCount (component π ω) := by
  have := score_nonempty
  have hc := ae_all_iff.mpr fun j => h (denseSeq Score j)
  filter_upwards [hc,component_finite] with ω hw hf
  exact comparison_le (fun f => (denseRange_denseSeq Score).induction_on f
    (comparison_closed (component π ω) B) hw)

end
end BLBC.Sweep.Local

