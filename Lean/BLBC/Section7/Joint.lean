import BLBC.Section7.Tight

/-!
# A joint limit that cannot be a projective velocity field
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set Finset Matrix Classical
open scoped ENNReal
noncomputable section

def residualTube (M : Mat) := {z : Pt × Pt | ‖z.2 - asField M z.1‖ < 1}

lemma field_cont (M : Mat) : Continuous (asField M) := by
  change Continuous (fun p => affineVelocity p (M *ᵥ hom p))
  simp [affineVelocity,hom,mulVec,dotProduct,Fin.sum_univ_three]
  constructor <;> fun_prop

lemma tube_open (M : Mat) : IsOpen (residualTube M) :=
  isOpen_lt (continuous_snd.sub ((field_cont M).comp continuous_fst)).norm continuous_const

lemma tube_count {P : Finset Pt} {w : Pt → Pt} {B L : ℕ} (hb : 0 < B) (hn : 0 < P.card)
    (hq : Quantile P w (cutoff B L P.card)) (M : Mat) :
    (joint P w : Measure (Pt × Pt)) (residualTube M) ≤
      ENNReal.ofReal (1 - 1/(divisor B L:ℝ)) := by
  rw [joint,empirical_apply (card_pos.mp hn) (tube_open M).measurableSet]
  have he : P.filter (fun p => moving w p ∈ residualTube M) =
      P.filter (fun p => ‖w p - asField M p‖ < 1) := by
    ext p
    rw [mem_filter,mem_filter]
    rfl
  exact ENNReal.ofReal_le_ofReal (cutoff_fraction hb hn (by rw [he]; exact hq.2 M))

lemma joint_fst {P : Finset Pt} (hn : 0 < P.card) (w : Pt → Pt) :
    (joint P w).map Prod.fst = empirical P id := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro U hu
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_fst hu,
    joint,empirical_apply (card_pos.mp hn) (measurable_fst hu),empirical_apply (card_pos.mp hn) hu]
  rfl

variable {A : ℕ → Finset Pt} {w : ℕ → Pt → Pt} {μ : ProbabilityMeasure (Pt × Pt)}
  {ν : ProbabilityMeasure Pt} {B L : ℕ}

theorem joint_position (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hs : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν))
    (ht : Tendsto (fun n => joint (A n) (w n)) atTop (𝓝 μ)) :
    (μ : Measure (Pt × Pt)).fst = (ν : Measure Pt) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht continuous_fst
  have h' : Tendsto (fun n => empirical (A n) id) atTop (𝓝 (μ.map Prod.fst)) :=
    h.congr' ((hn.eventually (eventually_gt_atTop 0)).mono fun _ hne => joint_fst hne _)
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h' hs)

theorem limit_tube (hb : 0 < B) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hq : ∀ n, Quantile (A n) (w n) (cutoff B L (A n).card))
    (ht : Tendsto (fun n => joint (A n) (w n)) atTop (𝓝 μ)) (M : Mat) :
    (μ : Measure (Pt × Pt)) (residualTube M) < 1 := by
  have hd := divisor_pos hb L
  have hp : 0 < 1 / (divisor B L:ℝ) := by positivity
  have he : ENNReal.ofReal (1 - 1/(divisor B L:ℝ)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).mpr (by linarith)
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht (tube_open M)).trans_lt
    (lt_of_le_of_lt ?_ he)
  have hle := (hn.eventually (eventually_gt_atTop 0)).mono fun n h => tube_count hb h (hq n) M
  exact (liminf_le_liminf hle).trans_eq (liminf_const _)

theorem no_projective_limit (hb : 0 < B) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hq : ∀ n, Quantile (A n) (w n) (cutoff B L (A n).card))
    (ht : Tendsto (fun n => joint (A n) (w n)) atTop (𝓝 μ)) (M : Mat) :
    ¬ (∀ᵐ z ∂(μ : Measure (Pt × Pt)), z.2 = asField M z.1) := by
  intro he
  have hmem : ∀ᵐ z ∂(μ : Measure (Pt × Pt)), z ∈ residualTube M := by
    filter_upwards [he] with z hz
    simp [residualTube,hz]
  have h := limit_tube hb hn hq ht M
  rw [← Measure.restrict_apply_univ,Measure.restrict_eq_self_of_ae_mem hmem,measure_univ] at h
  exact lt_irrefl _ h

end
end BLBC.Sweep
