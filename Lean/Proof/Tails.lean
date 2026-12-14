import Manuscript.Integrability
import Manuscript.WindowTails
import BLBC.Section8.Conditional
import BLBC.Section8.Vague

/-! Sections 10.2–10.3. Apply the split into small and large edge gaps
on the half-open unit window. The resulting bound controls the tails in
the finite laws, so the truncations preserve the full first moment. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1200000


open BLBC.Sweep.Local.Manuscript BoundedContinuousFunction
variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {L : ℕ}
  {ξ : Measure ℝ} [NullSingletonClass ξ] {ν : ProbabilityMeasure Pt}
  {π : ProbabilityMeasure Process}

lemma unit_count (P : Finset Pt) (d : SimpleGraph Pt) (w : Pt → Pt) (q : Pt) :
    Manuscript.X (raw P d w q) = ((hits P (pairs P) (window 0) q).card:ℝ) := by
  simp [Manuscript.X,observe,size_raw,cluster]

lemma law_tails (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (ht : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν))
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ p ∈ A n, p ∈ square)
    (hl : ∀ n, LineBound (A n) L) (D : ℕ → SimpleGraph Pt) (v : ℕ → Pt → Pt) :
    SmallTails (fun n => law m (A n) (D n) (v n)) := by
  intro ε hε
  have hb : window 0 ⊆ closedBall 0 1 := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    apply unit_norm
    simpa [window,vector_zero] using hz
  obtain ⟨K,hK,h⟩ := uniform_window_tails he ht hn hx hs hl hb (window_meas 0) hv
    (q := fun _ => id) (fun _ => MeasurePreserving.id (centers Q)) hε
  refine ⟨K,hK,.of_forall fun n r hr => ?_⟩
  have ht' : Measurable (tail r) :=
    X_meas.ite (measurableSet_lt measurable_const X_meas) measurable_const
  rw [law_map,value,lintegral_map ht'.ennreal_ofReal (raw_meas _ _ _),hm]
  apply le_trans _ (h n)
  refine lintegral_mono fun q => ?_
  simp only [tail,unit_count,id_eq,windowTail,count]
  split
  · rename_i hr'
    rw [ite_eq_left (lt_of_le_of_lt hr hr')]
    simp
  · simp

variable {τ : Measure View} [IsFiniteMeasure τ] {ρ : ℕ → ProbabilityMeasure Process}

theorem no_loss (ht : Tendsto ρ atTop (𝓝 π))
    (hf : ∀ᵐ ω ∂(π : Measure Process), finiteLists ω)
    (hi : ∀ F : View →ᵇ ℝ, (∀ z, 0 ≤ F z) →
      Tendsto (fun n => value (ρ n : Measure Process) (observe F)) atTop (𝓝 (value τ F)))
    (hu : SmallTails ρ) :
    average π = τ := by
  have hd : average π ≤ τ := dominated fun F hp => expectation_le ht hf hp (hi F hp)
  let : IsFiniteMeasure (average π) := ⟨(hd _).trans_lt (measure_lt_top _ _)⟩
  refine Measure.eq_of_le_of_measure_univ_eq hd (le_antisymm (hd _) ?_)
  have h := hi 1 (fun _ => zero_le_one)
  rw [value_one] at h
  rw [← value_one (average π),average_value π (1 : View →ᵇ ℝ).continuous.measurable
    (fun _ => zero_le_one)]
  exact ui_passage ht hf h hu

open Second ProbabilityTheory
variable {μ : ProbabilityMeasure Label}

theorem average_eq (hm : (m : Measure Pt) = centers Q) (hQ : MeasurableSet Q)
    (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (hp : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν))
    (hv : 0 < volume Q) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ p ∈ A n, p ∈ square)
    (hl : ∀ n, LineBound (A n) L)
    (hu : Tendsto (fun n => empiricalPairs (A n) (v n)) atTop (𝓝 (fullLimit ξ μ)))
    (hz : (fullLimit ξ μ : Measure PairData) (frontier (over Q)) = 0)
    (ht : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π))
    (hw : ∀ᵐ ω ∂(π : Measure Process), finiteLists ω) :
    average π = target Q (fullLimit ξ μ) := by
  let _ := target_finite hv (fullLimit ξ μ)
  refine AsWritten.no_loss ht hw ?_ (law_tails hm hv he hp hn hx hs hl D v)
  · intro F hp
    refine (scaled_limit hn hu hQ hv hz F hp).congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n h
    exact (finite_value hm hQ h (hx n) (hs n) (D n) (v n) F.continuous.measurable hp).symm

end
end BLBC.Sweep.Local.AsWritten
