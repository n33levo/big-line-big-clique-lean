import BLBC.Section8.Truncation

/-!
# Expected measure of a unit cell and the endpoint gap
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open BoundedContinuousFunction

def observed (ω : Process) : Measure View :=
  ∑ k ∈ Finset.range (size ω 0), Measure.dirac (view ω k)

def average (π : ProbabilityMeasure Process) := (π : Measure Process).bind observed

lemma observed_meas : Measurable observed := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [observed,sum_apply]
  exact observe_meas ((Measure.measurable_coe hS).comp Measure.measurable_dirac)

lemma average_value (π : ProbabilityMeasure Process) {F : View → ℝ} (hm : Measurable F)
    (hp : ∀ z, 0 ≤ F z) :
    value (average π) F = value (π : Measure Process) (observe F) := by
  unfold average value
  rw [Measure.lintegral_bind observed_meas.aemeasurable hm.ennreal_ofReal.aemeasurable]
  refine lintegral_congr fun ω => ?_
  rw [observed,lintegral_finsetSum_measure,observe,ENNReal.ofReal_sum_of_nonneg
    (fun k _ => hp (view ω k))]
  exact sum_congr rfl fun _ _ => lintegral_dirac _ _

def gap (z : View) := max ((z.2.2.2.1:ℝ) - z.2.2.1.1) 0

lemma gap_cont : Continuous gap := by unfold gap; fun_prop
lemma gap_nonneg (z : View) : 0 ≤ gap z := le_max_right _ _
lemma gap_le (z : View) : gap z ≤ 1 :=
  max_le ((sub_le_self _ z.2.2.1.1.property.1).trans z.2.2.2.1.property.2) zero_le_one

def gapTest : View →ᵇ ℝ := ofNormedAddCommGroup gap gap_cont 1 fun z => by
  rw [Real.norm_eq_abs,abs_of_nonneg (gap_nonneg z)]
  exact gap_le z

variable {P : Finset Pt} {L : ℕ} {D : SimpleGraph Pt} {w : Pt → Pt} {q : Pt}
  {m : ProbabilityMeasure Pt} {π : ProbabilityMeasure Process}
  {ρ : ℕ → ProbabilityMeasure Process} {F : View →ᵇ ℝ} {I : ℝ≥0∞}

theorem gap_raw (hn : 0 < P.card) (hx : InjOn Prod.fst (P : Set Pt))
    (hs : ∀ p ∈ P, p ∈ square) (hl : LineBound P L) :
    observe gap (raw P D w q) ≤ capacity L 1 := by
  rw [observe_raw hs]
  refine le_trans (sum_le_sum fun i hi => ?_) (unit_packing hn hx hs hl q)
  obtain ⟨hi,hj,he⟩ := mem_pairs.mp (cluster_mem.mp hi).1
  simp only [gap,pack,unitCoord,clip_eq (hs _ hi).1,clip_eq (hs _ hj).1,spread]
  rw [X_true hx,X_true hx] at he
  exact max_le le_rfl (sub_nonneg.mpr he.le)

lemma expectation_le (ht : Tendsto ρ atTop (𝓝 π))
    (hf : ∀ᵐ ω ∂(π : Measure Process), finiteLists ω) (hp : ∀ z, 0 ≤ F z)
    (hi : Tendsto (fun n => value (ρ n : Measure Process) (observe F)) atTop (𝓝 I)) :
    value (average π) F ≤ I := by
  let _ := TopologicalSpace.metrizableSpaceMetric Process
  rw [average_value π F.continuous.measurable hp]
  exact value_le ht (observe_meas F.continuous.measurable)
    (fun ω => sum_nonneg fun _ _ => hp _) (hf.mono fun _ h => observe_cont h F.continuous) hi

theorem expectation_gap (ht : Tendsto ρ atTop (𝓝 π))
    (hf : ∀ᵐ ω ∂(π : Measure Process), finiteLists ω)
    (hi : Tendsto (fun n => value (ρ n : Measure Process) (observe gap)) atTop (𝓝 I))
    (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂(ρ n : Measure Process), observe gap ω ≤ capacity L 1) :
    value (average π) gap = I := by
  let _ := TopologicalSpace.metrizableSpaceMetric Process
  rw [average_value π gap_cont.measurable gap_nonneg]
  exact value_eq ht (observe_meas gap_cont.measurable)
    (fun ω => sum_nonneg fun _ _ => gap_nonneg _) (hf.mono fun _ h => observe_cont h gap_cont)
    hi measureReal_nonneg hb

end
end BLBC.Sweep.Local

