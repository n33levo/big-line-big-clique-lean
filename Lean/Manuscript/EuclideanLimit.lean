import Manuscript.EuclideanTail

/-! §§8.2–8.3. Tightness and exclusion of a projective graph for the
Euclidean quantile, for every permitted η. -/
namespace BLBC.Sweep.Manuscript.Euclidean
open MeasureTheory Filter Topology Set Metric Classical
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {w : ℕ → Pt → Pt}
  {ξ : Measure ℝ} [NullSingletonClass ξ] {ν : ProbabilityMeasure Pt} {L Δ t B : ℕ}
  {η : ℝ} {μ : ProbabilityMeasure (Pt × Pt)}

theorem lemma_8_2 (hη : 0 < η) (hη' : η < 1/(100*(B:ℝ)*(L+1))) (hB : ThmBound L t Δ B) (hb : 0 < B)
    (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hw : ∀ n, IsMotion (A n) (w n) ∧ Quantile (A n) (w n) (orderStat (A n).card η))
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hq : ∀ n, ∀ p ∈ A n, p ∈ square) (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (ht : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν)) :
    IsTightMeasureSet (range (fun n => (empirical (A n) (w n) : Measure Pt))) ∧
    IsTightMeasureSet (range (fun n => (joint (A n) (w n) : Measure (Pt × Pt)))) := by
  have htail : TailBound A w := by
    intro C
    obtain ⟨K,hK,h⟩ := tail_count hη hη' hB hb ha hw hn hq he ht C
    refine ⟨K,hK,?_⟩
    filter_upwards [h] with n hh
    refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) hh
    intro p hp
    obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp,hl.trans_le (lower _)⟩
  constructor
  · apply tight_of_tail hn htail
    exact fun K => ⟨closedBall 0 K,isCompact_closedBall _ _,fun _ _ _ h => by
      simpa [mem_closedBall] using h⟩
  · unfold joint
    apply tight_of_tail hn htail
    exact fun K => ⟨square ×ˢ closedBall 0 K,square_compact.prod (isCompact_closedBall _ _),
      fun n p hp h => ⟨hq n p hp,show w n p ∈ closedBall (0:Pt) K by simpa [mem_closedBall] using h⟩⟩

def residualTube (M : Mat) := {z : Pt × Pt | ‖E (z.2 - asField M z.1)‖ < 1}

lemma tube_open (M : Mat) : IsOpen (residualTube M) :=
  isOpen_lt (E.continuous_of_finiteDimensional.comp
    (continuous_snd.sub ((field_cont M).comp continuous_fst))).norm continuous_const

lemma tube_count {P : Finset Pt} {w : Pt → Pt} (hn : 0 < P.card)
    (hq : Quantile P w (orderStat P.card η)) (M : Mat) :
    (joint P w : Measure (Pt × Pt)) (residualTube M) ≤ ENNReal.ofReal (1 - η) := by
  rw [joint,empirical_apply (Finset.card_pos.mp hn) (tube_open M).measurableSet]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by positivity)]
  have h := Nat.lt_ceil.mp (hq.2 M)
  exact h.le

theorem limit_tube (hη : 0 < η) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hq : ∀ n, Quantile (A n) (w n) (orderStat (A n).card η))
    (ht : Tendsto (fun n => joint (A n) (w n)) atTop (𝓝 μ)) (M : Mat) :
    (μ : Measure (Pt × Pt)) (residualTube M) < 1 := by
  have he : ENNReal.ofReal (1 - η) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).mpr (by linarith)
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht (tube_open M)).trans_lt
    (lt_of_le_of_lt ?_ he)
  have hle := (hn.eventually (eventually_gt_atTop 0)).mono fun n h => tube_count h (hq n) M
  exact (liminf_le_liminf hle).trans_eq (liminf_const _)

theorem lemma_8_3 (hη : 0 < η) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hq : ∀ n, Quantile (A n) (w n) (orderStat (A n).card η))
    (ht : Tendsto (fun n => joint (A n) (w n)) atTop (𝓝 μ)) (M : Mat) :
    ¬ (∀ᵐ z ∂(μ : Measure (Pt × Pt)), z.2 = asField M z.1) := by
  intro he
  have hmem : ∀ᵐ z ∂(μ : Measure (Pt × Pt)), z ∈ residualTube M := by
    filter_upwards [he] with z hz
    simp [residualTube,hz]
  have h := limit_tube hη hn hq ht M
  rw [← Measure.restrict_apply_univ,Measure.restrict_eq_self_of_ae_mem hmem,measure_univ] at h
  exact lt_irrefl _ h

end
end BLBC.Sweep.Manuscript.Euclidean
