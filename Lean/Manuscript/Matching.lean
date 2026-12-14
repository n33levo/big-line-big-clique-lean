import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! §10.1. Construct finite couplings by matching mass on small
continuity sets, then couple the two remaining marginals independently. -/
namespace BLBC.Manuscript.Coupling
open MeasureTheory ProbabilityTheory Filter Topology Set Metric Classical
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 2600
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ ν : ProbabilityMeasure X} {μn : ℕ → ProbabilityMeasure X}
  {ε : ℝ} {c : ℝ≥0∞} {S : Set X}

def far (X : Type) [MetricSpace X] (ε : ℝ) := {z : X × X | ε ≤ dist z.1 z.2}
lemma far_meas : MeasurableSet (far X ε) :=
  measurableSet_le measurable_const (measurable_fst.dist measurable_snd)

def Matched (μ ν : ProbabilityMeasure X) (ε : ℝ) (c : ℝ≥0∞) (S : Set X) :=
  ∃ γ : Measure (X × X), γ.fst = c • (μ : Measure X).restrict S ∧
    γ.snd ≤ (ν : Measure X).restrict S ∧ γ (far X ε) = 0

omit [BorelSpace X] [SecondCountableTopology X] in
lemma match_empty (μ ν : ProbabilityMeasure X) (ε : ℝ) (c : ℝ≥0∞) :
    Matched μ ν ε c ∅ := by
  refine ⟨0,?_⟩
  simp [Measure.fst,Measure.snd]

omit [BorelSpace X] [SecondCountableTopology X] in
lemma match_union {T : Set X} (hd : Disjoint S T) (ht : MeasurableSet T)
    (h : Matched μ ν ε c S) (h' : Matched μ ν ε c T) : Matched μ ν ε c (S ∪ T) := by
  obtain ⟨α,ha,ha',ha''⟩ := h
  obtain ⟨β,hb,hb',hb''⟩ := h'
  refine ⟨α+β,?_,?_,?_⟩
  · rw [Measure.fst_add,ha,hb,Measure.restrict_union hd ht,smul_add]
  · rw [Measure.snd_add,Measure.restrict_union hd ht]
    exact add_le_add ha' hb'
  · rw [add_apply,ha'',hb'',add_zero]

lemma one_cell (_hc : c < 1) (hs : MeasurableSet S)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y < ε)
    (h : c * (μ : Measure X) S ≤ (ν : Measure X) S) :
    Matched μ ν ε c S := by
  let A := c • (μ : Measure X).restrict S
  have ha : A univ = c * (μ : Measure X) S := by simp [A]
  let : IsFiniteMeasure A := ⟨by rw [ha]; exact h.trans_lt (measure_lt_top _ _)⟩
  by_cases hz : (ν : Measure X) S = 0
  · have he : A = 0 := Measure.measure_univ_eq_zero.mp (by rw [ha]; exact le_antisymm (h.trans_eq hz) bot_le)
    exact ⟨0,by change (0 : Measure (X × X)).fst = A; rw [he]; simp [Measure.fst],by simp [Measure.snd]; exact bot_le,by simp⟩
  let B := ((ν : Measure X) S)⁻¹ • (ν : Measure X).restrict S
  have hb : B univ = 1 := by
    simp only [B,smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hz (measure_ne_top _ _)
  let : IsProbabilityMeasure B := ⟨hb⟩
  refine ⟨A.prod B,Measure.fst_prod,?_,?_⟩
  · rw [Measure.snd,Measure.map_snd_prod,ha]
    unfold B
    rw [smul_smul]
    have hl : c * (μ : Measure X) S * ((ν : Measure X) S)⁻¹ ≤ 1 :=
      (ENNReal.mul_inv_le_iff hz (measure_ne_top _ _)).mpr (by rw [one_mul]; exact h)
    intro U
    rw [smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left zero_le hl
  · have a : ∀ᵐ x ∂A, x ∈ S :=
      (ae_restrict_mem hs).filter_mono (Measure.ae_smul_measure_le _)
    have b : ∀ᵐ x ∂B, x ∈ S :=
      (ae_restrict_mem hs).filter_mono (Measure.ae_smul_measure_le _)
    rw [measure_eq_zero_iff_ae_notMem]
    apply (Measure.ae_prod_iff_ae_ae far_meas.compl).mpr
    filter_upwards [a] with x hx
    filter_upwards [b] with y hy
    exact (hd x hx y hy).not_ge

lemma match_cell (ht : Tendsto μn atTop (𝓝 μ)) (hc : c < 1)
    (hs : MeasurableSet S) (hb : (μ : Measure X) (frontier S) = 0)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y < ε) :
    ∀ᶠ n in atTop, Matched μ (μn n) ε c S := by
  by_cases hz : (μ : Measure X) S = 0
  · exact Eventually.of_forall fun _ => one_cell hc hs hd (by simp [hz])
  have h₁ := ENNReal.mul_lt_mul_left hz (measure_ne_top _ _) hc
  rw [one_mul] at h₁
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht hb
  exact (h.eventually_const_lt h₁).mono fun _ h' => one_cell hc hs hd h'.le

lemma finite_match (ht : Tendsto μn atTop (𝓝 μ)) (hc : c < 1)
    (U : X → Set X) (hu : ∀ x, IsOpen (U x)) (hb : ∀ x, (μ : Measure X) (frontier (U x)) = 0)
    (hd : ∀ x, ∀ p ∈ U x, ∀ q ∈ U x, dist p q < ε) (I : Finset X) :
    (μ : Measure X) (frontier (⋃ i ∈ I, U i)) = 0 ∧
      ∀ᶠ n in atTop, Matched μ (μn n) ε c (⋃ i ∈ I, U i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, frontier_empty, measure_empty]
    exact ⟨trivial,Eventually.of_forall fun _ => match_empty _ _ _ _⟩
  | @insert i I hi ih =>
    let V := ⋃ j ∈ I, U j
    have hv : IsOpen V := isOpen_iUnion fun j => isOpen_iUnion fun _ => hu j
    have hn : (μ : Measure X) (frontier (U i) ∪ frontier V) = 0 := measure_union_null (hb i) ih.1
    rw [Finset.set_biUnion_insert]
    refine ⟨measure_mono_null ((frontier_union_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right)) hn,?_⟩
    have h' : (μ : Measure X) (frontier (U i ∩ Vᶜ)) = 0 := by
      apply measure_mono_null ((frontier_inter_subset _ _).trans _) hn
      rw [frontier_compl]
      exact union_subset_union inter_subset_left inter_subset_right
    have h := match_cell ht hc ((hu i).measurableSet.inter hv.measurableSet.compl) h'
      (fun p hp q hq => hd i p hp.1 q hq.1)
    filter_upwards [ih.2,h] with n a b
    rw [show U i ∪ V = (U i ∩ Vᶜ) ∪ V by tauto_set]
    exact match_union (disjoint_compl_left.mono_left inter_subset_right) hv.measurableSet b a

end
end BLBC.Manuscript.Coupling
