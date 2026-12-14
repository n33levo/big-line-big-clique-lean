import BLBC.Section4.Marks
import BLBC.Section4.Weak

/-!
# Pair, hidden-pair and blocker measures and simultaneous weak limits
-/
namespace BLBC.Sweep
open MeasureTheory Topology Filter Finset BoundedContinuousFunction Classical
open scoped NNReal
noncomputable section

def M (P : Finset Pt) : FiniteMeasure PairMark := sample P.card (pairs P) (pairMark P)
def H (P : Finset Pt) : FiniteMeasure PairMark := sample P.card (hidden P) (pairMark P)
def T (P : Finset Pt) : FiniteMeasure TripleMark := sample P.card (hidden P) (tripleMark P)

variable {P : Finset Pt} {L : ℕ}

lemma ends_continuous : Continuous ends := by unfold ends; fun_prop
lemma adj_continuous (b : Bool) : Continuous (adj b) := by
  cases b <;> unfold adj <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem T_ends (P : Finset Pt) : (T P).map ends = H P := by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro g
  rw [FiniteMeasure.toMeasure_map,integral_map ends_continuous.measurable.aemeasurable
    g.continuous.aestronglyMeasurable,T,H,sample_integral,sample_integral]
  rfl

lemma H_test (P : Finset Pt) (g : PairMark → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (∫ x, g x ∂(H P)) ≤ ∫ x, g x ∂(M P) := by
  rw [H,M,sample_integral,sample_integral]
  exact div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hg _)) (sq_nonneg _)

lemma adj_test (hL : LineBound P L) (b : Bool) (g : PairMark →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x) :
    (∫ x, g x ∂((T P).map (adj b))) ≤ L * ∫ x, g x ∂(M P) := by
  rw [FiniteMeasure.toMeasure_map,integral_map (adj_continuous b).measurable.aemeasurable
    g.continuous.aestronglyMeasurable,T,M,sample_integral,sample_integral,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ = ∑ p ∈ hidden P, g (pairMark P (side P b p)) := by
      exact sum_congr rfl fun p hp => congrArg g (adj_mark b hp)
    _ = ∑ q ∈ pairs P, ∑ p ∈ (hidden P).filter (fun p => side P b p = q), g (pairMark P q) :=
      (sum_fiberwise_of_maps_to' (g := side P b) (fun _ h => side_mem b h)
        (fun q => g (pairMark P q))).symm
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun q _ => ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (side_card hL b q)) (hg _)

lemma scaled_integral (μ : FiniteMeasure PairMark) (g : PairMark → ℝ) (k : ℕ) :
    (∫ x, g x ∂((k:ℝ≥0) • (μ : Measure PairMark))) = k * ∫ x, g x ∂μ := by
  rw [integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,NNReal.coe_natCast]

theorem projections (hL : LineBound P L) :
    (T P).map ends = H P ∧ (H P : Measure PairMark) ≤ M P ∧
    ∀ b, ((T P).map (adj b) : Measure PairMark) ≤ (L:ℝ≥0) • (M P : Measure PairMark) := by
  refine ⟨T_ends P,measure_le_tests fun f hf _ => H_test P _ hf,fun b => ?_⟩
  apply measure_le_tests
  intro f hf _
  rw [scaled_integral]
  exact adj_test hL b f hf

lemma sample_bound {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (f : Pt × Pt → E) {S : Finset (Pt × Pt)} (hs : S ⊆ pairs P) :
    ((sample P.card S f).mass : ℝ) ≤ 1/2 := by
  rw [sample_mass]
  by_cases hn : P.card = 0
  · simp [hn]
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  have hle : S.card * 2 ≤ P.card ^ 2 := by
    rw [sq]
    exact (Nat.mul_le_mul_right 2 (card_le_card hs)).trans
      ((pair_count P).le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  exact_mod_cast hle

lemma M_bound (P : Finset Pt) : (M P).mass ≤ 1 := by
  apply NNReal.coe_le_coe.mp
  exact (sample_bound (pairMark P) (Subset.refl _)).trans (by norm_num)

lemma T_bound (P : Finset Pt) : (T P).mass ≤ 1 := by
  apply NNReal.coe_le_coe.mp
  exact (sample_bound (P := P) (tripleMark P) (filter_subset _ _)).trans (by norm_num)

/-- Simultaneous extraction, with the hidden measure fixed by the endpoint projection. -/
theorem extract (A : ℕ → Finset Pt) :
    ∃ (φ : ℕ → ℕ) (μ : FiniteMeasure PairMark) (τ : FiniteMeasure TripleMark), StrictMono φ ∧
    Tendsto (fun n => M (A (φ n))) atTop (𝓝 μ) ∧
    Tendsto (fun n => H (A (φ n))) atTop (𝓝 (τ.map ends)) ∧
    Tendsto (fun n => T (A (φ n))) atTop (𝓝 τ) := by
  obtain ⟨μ,φ,hφ,hμ⟩ := extract_finite (show IsCompact pairCube from isCompact_Icc)
    (fun n => M (A n)) (fun _ => M_bound _) (fun _ => sample_outside _ _ _ (fun _ h => pair_mem h))
  obtain ⟨τ,ψ,hψ,hτ⟩ := extract_finite (show IsCompact tripleCube from isCompact_Icc)
    (fun n => T (A (φ n))) (fun _ => T_bound _) (fun _ => sample_outside _ _ _ (fun _ h => triple_mem h))
  refine ⟨φ ∘ ψ,μ,τ,hφ.comp hψ,hμ.comp hψ.tendsto_atTop,?_,hτ⟩
  simp_rw [← T_ends]
  exact (FiniteMeasure.continuous_map ends_continuous).continuousAt.tendsto.comp hτ

theorem limit_projections {A : ℕ → Finset Pt} (hL : ∀ n, LineBound (A n) L)
    {μ : FiniteMeasure PairMark} {τ : FiniteMeasure TripleMark}
    (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 μ))
    (hτ : Tendsto (fun n => T (A n)) atTop (𝓝 τ)) :
    (τ.map ends : Measure PairMark) ≤ μ ∧
    ∀ b, (τ.map (adj b) : Measure PairMark) ≤ (L:ℝ≥0) • (μ : Measure PairMark) := by
  constructor
  · apply measure_le_tests
    intro g hg _
    have h := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hτ ends_continuous
    simp_rw [T_ends] at h
    exact le_of_tendsto_of_tendsto' (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h g)
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ g) fun n => H_test (A n) _ hg
  · intro b
    apply measure_le_tests
    intro g hg _
    have h := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hτ (adj_continuous b)
    rw [scaled_integral]
    exact le_of_tendsto_of_tendsto' (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h g)
      ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ g).const_mul (L:ℝ))
      fun n => adj_test (hL n) b g hg

end
end BLBC.Sweep
