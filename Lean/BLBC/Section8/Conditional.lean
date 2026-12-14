import BLBC.Section8.Support

/-!
# Joint mean of center, position and endpoint marks

The whole joint law is identified, so the center can be tested by
arbitrary bounded Borel functions. In particular this identifies the
conditional mean without choosing versions separately for each test.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Second ProbabilityTheory

variable {L : ℕ} {m : ProbabilityMeasure Pt} {Q : Set Pt} {π : ProbabilityMeasure Process}
  {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {ξ : Measure ℝ} [IsProbabilityMeasure ξ] {μ : ProbabilityMeasure Label}

lemma gap_bound (m : ProbabilityMeasure Pt) {P : Finset Pt}
    (hn : 0 < P.card) (hx : InjOn Prod.fst (P : Set Pt))
    (hs : ∀ p ∈ P, p ∈ square) (hl : LineBound P L)
    (D : SimpleGraph Pt) (w : Pt → Pt) :
    ∀ᵐ ω ∂(law m P D w : Measure Process), observe gap ω ≤ capacity L 1 := by
  rw [law_map]
  apply (ae_map_iff (raw_meas _ _ _).aemeasurable
    (measurableSet_le (observe_meas gap_cont.measurable) measurable_const)).mpr
  exact ae_of_all _ fun _ => gap_raw hn hx hs hl

theorem average_eq (hm : (m : Measure Pt) = centers Q) (hQ : MeasurableSet Q)
    (hv : 0 < volume Q) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ p ∈ A n, p ∈ square)
    (hl : ∀ n, LineBound (A n) L) (hj : (μ : Measure Label).fst = ξ.prod unitVolume)
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (hu : Tendsto (fun n => empiricalPairs (A n) (v n)) atTop (𝓝 (fullLimit ξ μ)))
    (hz : (fullLimit ξ μ : Measure PairData) (frontier (over Q)) = 0)
    (ht : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π)) :
    average π = target Q (fullLimit ξ μ) := by
  let _ := target_finite hv (fullLimit ξ μ)
  refine no_loss (L := L) ht (finite_ae hm hv hn ht) ?_ (target_gap hj hξ Q) ?_
  · intro F hp
    refine (scaled_limit hn hu hQ hv hz F hp).congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n h
    exact (finite_value hm hQ h (hx n) (hs n) (D n) (v n) F.continuous.measurable hp).symm
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n h
    exact gap_bound m h (hx n) (hs n) (hl n) (D n) (v n)

theorem conditional_mean [NullSingletonClass ξ] {κ : VelocityKernel} [IsMarkovKernel κ]
    (hm : (m : Measure Pt) = centers Q) (hc : IsCompact Q) (hv : 0 < volume Q)
    (hconv : Convex ℝ Q) (hsub : Q ⊆ linear ξ '' domain)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ p ∈ A n, p ∈ square)
    (hl : ∀ n, LineBound (A n) L)
    (hj : (ξ.prod unitVolume) ⊗ₘ κ = (μ : Measure Label))
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (hu : Tendsto (fun n => empiricalPairs (A n) (v n)) atTop (𝓝 (fullLimit ξ μ)))
    (ht : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π)) :
    average π = target Q (pairLaw ξ κ) := by
  have hf : (μ : Measure Label).fst = ξ.prod unitVolume := by rw [← hj,Measure.fst_compProd]
  rw [average_eq hm hc.measurableSet hv hn hx hs hl hf hξ hu
    (null_boundary hj hξ hc.isClosed hconv hsub) ht]
  change target Q (push ξ (μ : Measure Label)) = _
  unfold target
  rw [law_restrict hj hξ hc.measurableSet hsub]

end
end BLBC.Sweep.Local

