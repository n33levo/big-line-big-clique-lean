import Proof.Variance
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The last step of Section 13. The vanishing variance applies to every
bounded continuous test. Continuous approximations of closed sets and
a countable generator provide a single full-measure event. -/
namespace BLBC.Sweep.Layers.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Local Second Spatial ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1400000

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {Q : Set Pt} {π : ProbabilityMeasure Process}

def approach (S : Set Pt) (n : ℕ) (x : Pt) : ℝ :=
  thickenedIndicator (δ := 1/((n:ℝ)+1)) (by positivity) S x

lemma approach_cont (S : Set Pt) (n : ℕ) : Continuous (approach S n) :=
  NNReal.continuous_coe.comp (thickenedIndicator _ _).continuous

lemma approach_bound (S : Set Pt) (n : ℕ) (x : Pt) : ‖approach S n x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ approach S n x from NNReal.coe_nonneg _)]
  exact NNReal.coe_le_coe.mpr (thickenedIndicator_le_one (δ := 1/((n:ℝ)+1)) (by positivity) S x)

lemma approach_limit {S : Set Pt} (hs : IsClosed S) (μ : Measure Pt) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ x, approach S n x ∂μ) atTop (𝓝 (μ.real S)) :=
  tendsto_integral_thickenedIndicator_of_isClosed μ hs (fun n => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat

variable (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1)
  (hc : (π : Measure Process).map Prod.fst = Local.centers Q) (hQ : MeasurableSet Q)
  (ha : Local.average π = target Q (pairLaw ξ κ))
  (hp : ∀ᵐ ω ∂(π : Measure Process), pairCount (component π ω) = gapProduct ξ (intensityScale ξ)
    ∧ OnLine ξ ω (component π ω))

include hξ hc hQ ha hp

theorem continuous_test {f : Pt → ℝ} (hf : Continuous f)
    {C : ℝ} (hb : ∀ z, ‖f z‖ ≤ C) :
    ∀ᵐ ω ∂(π : Measure Process), (∫ z, f z ∂inferred ξ π ω) =
      ∫ z, f z ∂original ξ κ (inverse ξ ω.1) := by
  let g := fun z => ENNReal.ofReal (f z + C)
  have hg : Measurable g := (hf.measurable.add measurable_const).ennreal_ofReal
  have hb' (z : Pt) : g z ≤ ENNReal.ofReal (C+C) :=
    ENNReal.ofReal_le_ofReal (add_le_add_left ((le_abs_self _).trans (hb z)) _)
  have he (μ : Measure Pt) [IsProbabilityMeasure μ] :
      (∫ z, f z ∂μ) + C = (expected g μ).toReal := by
    have hfi : Integrable f μ := (integrable_const C).mono' hf.aestronglyMeasurable
      (ae_of_all μ hb)
    have hnn : 0 ≤ᵐ[μ] (fun z => f z + C) := ae_of_all μ fun z =>
      by
        change (0:ℝ) ≤ f z + C
        have hneg : -f z ≤ C := (neg_le_abs _).trans (hb z)
        linarith
    have h := integral_eq_lintegral_of_nonneg_ae hnn (hfi.add (integrable_const C)).aestronglyMeasurable
    rw [integral_add hfi (integrable_const C),integral_const,probReal_univ,one_smul] at h
    exact h
  filter_upwards [inferred_ae hξ hp,conditional_variance hξ hc hQ ha hp hg
    ENNReal.ofReal_ne_top hb'] with ω h hω
  have := h.1
  apply add_right_cancel (b := C)
  rw [he,he,hω]

lemma closed_test {S : Set Pt} (hS : IsClosed S) :
    ∀ᵐ ω ∂(π : Measure Process), inferred ξ π ω S = original ξ κ (inverse ξ ω.1) S := by
  have ht := ae_all_iff.mpr fun n : ℕ =>
    continuous_test hξ hc hQ ha hp (approach_cont S n) (approach_bound S n)
  filter_upwards [inferred_ae hξ hp,ht] with ω h hω
  have := h.1
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact tendsto_nhds_unique (approach_limit hS (inferred ξ π ω))
    ((approach_limit hS (original ξ κ (inverse ξ ω.1))).congr fun n => (hω n).symm)

lemma measurable_test {S : Set Pt} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂(π : Measure Process), inferred ξ π ω S = original ξ κ (inverse ξ ω.1) S := by
  have hm : (inferInstance : MeasurableSpace Pt) = MeasurableSpace.generateFrom {s | IsClosed s} := by
    rw [BorelSpace.measurable_eq (α := Pt),borel_eq_generateFrom_isClosed]
  induction S, hS using MeasurableSpace.induction_on_inter hm isPiSystem_isClosed with
  | empty => simp
  | basic s hs => exact closed_test hξ hc hQ ha hp hs
  | compl s hs ih =>
    filter_upwards [inferred_ae hξ hp,ih] with ω h hω
    have := h.1
    rw [prob_compl_eq_one_sub hs,prob_compl_eq_one_sub hs,hω]
  | iUnion f hd hm ih =>
    filter_upwards [ae_all_iff.mpr ih] with ω hω
    rw [measure_iUnion hd hm,measure_iUnion hd hm]
    exact tsum_congr hω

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
  have hz : ∀ᵐ ω ∂(π : Measure Process), ∀ s ∈ C,
      inferred ξ π ω s = original ξ κ (inverse ξ ω.1) s :=
    (ae_ball_iff hcnt).mpr fun s hs => measurable_test hξ hc hQ ha hp (hmeas s hs)
  filter_upwards [hz,inferred_ae hξ hp] with ω h hω
  obtain ⟨hprob,_,a,hm'⟩ := hω
  exact ⟨a,(ext_of_generate_finite C hm hpi h (by simp)).symm.trans hm'⟩

end
end BLBC.Sweep.Layers.AsWritten
