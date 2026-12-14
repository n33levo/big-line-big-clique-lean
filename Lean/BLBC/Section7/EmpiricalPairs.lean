import BLBC.Section7.PairLaw
import BLBC.Section7.Ordered

/-!
# The finite pair measure and its weak limit

Each ordered pair of labels has weight n⁻² and is located at the
strict prefix of its joining line.
-/
namespace BLBC.Sweep.Second
open MeasureTheory Set Topology Filter Finset BoundedContinuousFunction
noncomputable section

def pairAt (P : Finset Pt) (w : Pt → Pt) (ij : Pt × Pt) :=
  finiteData P (moving w ij.1,moving w ij.2)

def empiricalPairs (P : Finset Pt) (w : Pt → Pt) :=
  sample P.card (pairs P) (pairAt P w)

variable {P : Finset Pt} {w : Pt → Pt} {ξ : Measure ℝ}

lemma empirical_double {E : Type} [MeasurableSpace E] [Nonempty E] [MeasurableSingletonClass E]
    (hn : 0 < P.card) (f : Pt → E) (g : E × E → ℝ)
    (hi : Integrable g ((empirical P f : Measure E).prod (empirical P f : Measure E))) :
    (∫ z, g z ∂((empirical P f).prod (empirical P f) : Measure (E × E))) =
      (∑ p ∈ P ×ˢ P, g (f p.1,f p.2)) / (P.card:ℝ)^2 := by
  let : SFinite (empirical P f : Measure E) := prob_sfinite _
  rw [ProbabilityMeasure.toMeasure_prod,integral_prod _ hi,empirical_integral hn f,sum_product]
  simp_rw [empirical_integral hn f]
  rw [← Finset.sum_div,div_div, sq]

lemma pairs_integral (w : Pt → Pt) (hn : 0 < P.card) (hx : InjOn Prod.fst (P : Set Pt))
    (F : PairData →ᵇ ℝ) :
    (∫ z, F z ∂(empiricalPairs P w : Measure PairData)) =
    ∫ e, ordered (finiteData P) F e ∂((joint P w).prod (joint P w) : Measure Endpoints) := by
  have hi : Integrable (ordered (finiteData P) F)
      ((joint P w : Measure Label).prod (joint P w : Measure Label)) := by
    rw [← ProbabilityMeasure.toMeasure_prod]
    exact Integrable.of_bound (ordered_meas (finiteData_meas P) F).aestronglyMeasurable ‖F‖
      (Eventually.of_forall (ordered_bound _ _))
  rw [empiricalPairs,sample_integral,joint,empirical_double hn _ _ hi,pairs,sum_filter]
  simp only [ordered,pairAt,moving,X_true hx]
  rfl

lemma push_test [IsProbabilityMeasure ξ] (μ : Measure Label) (F : PairData →ᵇ ℝ) :
    (∫ z, F z ∂push ξ μ) = ∫ e, ordered (limitData ξ) F e ∂μ.prod μ := by
  rw [push,integral_map limitData_meas.aemeasurable F.continuous.aestronglyMeasurable,
    ← integral_indicator ascending_meas]
  apply integral_congr_ae
  filter_upwards with e
  by_cases h : e ∈ ascending
  · rw [indicator_of_mem h,ordered,ite_eq_left (show e.1.1.1 < e.2.1.1 from h)]
  · rw [indicator_of_notMem h,ordered,ite_eq_right (show ¬ e.1.1.1 < e.2.1.1 from h)]

def fullLimit (ξ : Measure ℝ) (μ : ProbabilityMeasure Label) : FiniteMeasure PairData :=
  ⟨push ξ (μ : Measure Label),by
    unfold push
    let : IsFiniteMeasure ((μ : Measure Label).prod (μ : Measure Label)) :=
      ProbabilityMeasure.toMeasure_prod μ μ ▸ (inferInstance : IsFiniteMeasure
        (μ.prod μ : Measure Endpoints))
    infer_instance⟩

variable {A : ℕ → Finset Pt} {v : ℕ → Pt → Pt} {ν : ProbabilityMeasure Pt}
  {μ : ProbabilityMeasure Label}

set_option maxHeartbeats 700000 in
theorem pairs_limit [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (he : (ν : Measure Pt) = ξ.prod unitVolume) (hf : (μ : Measure Label).fst = ξ.prod unitVolume)
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (ha : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν))
    (hw : Tendsto (fun n => joint (A n) (v n)) atTop (𝓝 μ))
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) :
    Tendsto (fun n => empiricalPairs (A n) (v n)) atTop (𝓝 (fullLimit ξ μ)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  change Tendsto _ _ (𝓝 (∫ z, F z ∂push ξ (μ : Measure Label)))
  rw [push_test]
  refine (ordered_limit he hf hξ hn ha hw F).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n h
  exact (pairs_integral _ h (hx n) F).symm

end
end BLBC.Sweep.Second
