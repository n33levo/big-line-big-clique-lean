import BLBC.Section8.Single

/-!
# The exact finite expectation formula in Lemma 8.1
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Second

variable {F : View → ℝ≥0∞} {P : Finset Pt} {Q : Set Pt} {m : ProbabilityMeasure Pt}

theorem scaled_integral (hf : Measurable F) (hn : 0 < P.card) (hQ : MeasurableSet Q)
    (w : Pt → Pt) : (∫⁻ x, F x ∂scaledMean Q P.card (empiricalPairs P w)) =
      (volume Q)⁻¹ * (((P.card:ℝ≥0∞)^2)⁻¹ * ∑ i ∈ pairs P,
        ∫⁻ z, integrand F P.card Q (Second.pairAt P w i,z) ∂(uniform : Measure Pt)) := by
  rw [scaledMean,lintegral_smul_measure,smul_eq_mul,lintegral_map hf assemble_cont.measurable,
    ← lintegral_indicator (zone_meas hQ),resample,FiniteMeasure.toMeasure_map,
    lintegral_map ((show Measurable (fun a => F (assemble a)) from hf.comp assemble_cont.measurable).indicator (zone_meas hQ))
      (relocate_cont _).measurable,FiniteMeasure.toMeasure_prod]
  change (volume Q)⁻¹ * (∫⁻ s, integrand F P.card Q s ∂(empiricalPairs P w : Measure PairData).prod
    (uniform : Measure Pt)) = _
  rw [lintegral_prod _ (integrand_meas hf _ hQ).aemeasurable,empiricalPairs,sample_lintegral hn]

lemma observe_single (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square)
    (D : SimpleGraph Pt) (w : Pt → Pt) (q : Pt) (F : View → ℝ≥0∞) :
    observe F (raw P D w q) = ∑ i ∈ pairs P, single F P.card (Second.pairAt P w i) q := by
  rw [observe_raw hs,cluster,hits,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [show Second.pairAt P w i = _ from pair_origin hx hs w i.1 i.2]
  by_cases h : zoom P.card (origin P i.1 i.2) q ∈ unitCell <;>
    simp [single,window,vector_zero,site,h,compactify,pack]

theorem finite_mean (hm : (m : Measure Pt) = centers Q) (hQ : MeasurableSet Q)
    (hn : 0 < P.card) (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square)
    (D : SimpleGraph Pt) (w : Pt → Pt) (hf : Measurable F) :
    (∫⁻ ω, observe F ω ∂(law m P D w : Measure Process)) =
      ∫⁻ z, F z ∂scaledMean Q P.card (empiricalPairs P w) := by
  rw [law_map,lintegral_map (observe_meas hf) (raw_meas _ _ _),hm,scaled_integral hf hn hQ]
  simp_rw [observe_single hx hs]
  rw [lintegral_finsetSum _ (fun i _ => single_meas hf P.card (Second.pairAt P w i)),
    Finset.mul_sum,Finset.mul_sum]
  exact sum_congr rfl fun i _ => single_mean hf hn hQ _

theorem finite_value (hm : (m : Measure Pt) = centers Q) (hQ : MeasurableSet Q)
    (hn : 0 < P.card) (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square)
    (D : SimpleGraph Pt) (w : Pt → Pt) {G : View → ℝ} (hg : Measurable G) (hp : ∀ z, 0 ≤ G z) :
    value (law m P D w : Measure Process) (observe G) =
      value (scaledMean Q P.card (empiricalPairs P w)) G := by
  unfold value
  rw [← finite_mean hm hQ hn hx hs D w hg.ennreal_ofReal]
  exact lintegral_congr fun ω => ENNReal.ofReal_sum_of_nonneg fun _ _ => hp _

end
end BLBC.Sweep.Local

