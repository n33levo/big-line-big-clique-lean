import Manuscript.Weighted
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
/-! Rank intervals and Lipschitz tests for the first sweep. -/
namespace BLBC.Sweep.Manuscript.First
open Classical Finset MeasureTheory Filter Topology BoundedContinuousFunction
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 800000

variable {P Q : Finset Pt} {D : SimpleGraph Pt} {i : Pt} {B t Δ L m : ℕ}

/-- The criterion is proved with Lipschitz approximations to compact sets. -/
lemma lipschitz_tests {μ ν : Measure PairMark} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (g : PairMark →ᵇ ℝ) (K : ℝ≥0), LipschitzWith K g →
      (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) → (∫ x, g x ∂μ) ≤ ∫ x, g x ∂ν) :
    μ ≤ ν := by
  refine Measure.le_iff.mpr fun U hu => ?_
  rw [hu.measure_eq_iSup_isCompact μ]
  refine iSup_le fun S => iSup_le fun hs => iSup_le fun hk => le_trans ?_ (measure_mono hs)
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd : ∀ n, 0 < d n := fun n => by unfold d; positivity
  have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply le_of_tendsto_of_tendsto
    (tendsto_integral_thickenedIndicator_of_isClosed μ hk.isClosed hd ht)
    (tendsto_integral_thickenedIndicator_of_isClosed ν hk.isClosed hd ht)
  filter_upwards with n
  let g := thickenedIndicator (hd n) S
  have hl : LipschitzWith (d n).toNNReal⁻¹ (fun x => (g x : ℝ)) :=
    lipschitzWith_thickenedIndicator (hd n) S
  let f : PairMark →ᵇ ℝ := {
    toFun := fun x => g x
    continuous_toFun := hl.continuous
    map_bounded' := ⟨1,fun x y => by
      rw [Real.dist_eq,abs_le]
      have hx : (g x : ℝ) ≤ 1 := thickenedIndicator_le_one (hd n) S x
      have hy : (g y : ℝ) ≤ 1 := thickenedIndicator_le_one (hd n) S y
      constructor <;> linarith [(g x).coe_nonneg,(g y).coe_nonneg]⟩ }
  exact h f _ hl (fun x => (g x).coe_nonneg) (fun x => thickenedIndicator_le_one (hd n) S x)

def step (P : Finset Pt) (r : Pt → ℝ) (x : Pt) : Pt :=
  (1/(P.card:ℝ),r x/P.card)

lemma step_norm {r : Pt → ℝ} (hr : ∀ x ∈ P, r x ∈ Set.Icc (0:ℝ) 1)
    (x : Pt) (hx : x ∈ P) : ‖step P r x‖ ≤ Real.sqrt 2 / P.card := by
  have h₁ : 1 ≤ Real.sqrt 2 := by norm_num
  obtain ⟨h₂,h₃⟩ := hr x hx
  simp only [step,Prod.norm_def,Real.norm_eq_abs,max_le_iff,
    abs_of_nonneg (show (0:ℝ) ≤ 1 / P.card by positivity),
    abs_of_nonneg (show (0:ℝ) ≤ r x / P.card by positivity)]
  exact ⟨div_le_div_of_nonneg_right h₁ (by positivity),
    div_le_div_of_nonneg_right (h₃.trans h₁) (by positivity)⟩

lemma mark_eq (P : Finset Pt) (i j : Pt) (r : Pt → ℝ) :
    Submission.mark P (X P) i (step P r) (slope P i j) =
      ((∑ x ∈ P, under P i (slope P i j) x) / P.card,
       (∑ x ∈ P, under P i (slope P i j) x * r x) / P.card) := by
  change (∑ x ∈ P, (if x.2-i.2 < slope P i j*(X P x-X P i) then (1:ℝ) else 0) •
    step P r x) = _
  have e (x : Pt) : (if x.2-i.2 < slope P i j*(X P x-X P i) then (1:ℝ) else 0) =
      under P i (slope P i j) x := by
    unfold under intercept
    simp only [show x.2-i.2 < slope P i j*(X P x-X P i) ↔
      x.2 - slope P i j*X P x < i.2 - slope P i j*X P i by constructor <;> intro h <;> linarith]
  simp_rw [e,Finset.sum_div]
  apply Prod.ext
  · simp [Prod.fst_sum,step,div_eq_mul_inv]
  · simp [Prod.snd_sum,step,mul_div_assoc]

def rankGroup (P : Finset Pt) (m : ℕ) (i : Pt) (r : ℕ) :=
  (Sweep.partners P i).filter fun j => bin m (R P j) = r

private lemma mix_min_max {u v x y z : ℝ} (hu : 0 < u) (hv : 0 < v)
    (he : (u + v) * z = u*x + v*y) :
    min x y ≤ z ∧ z ≤ max x y := by
  constructor
  · apply le_of_mul_le_mul_left _ (add_pos hu hv)
    rw [he,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu.le)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hv.le)
  · apply le_of_mul_le_mul_left _ (add_pos hu hv)
    rw [he,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu.le)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hv.le)

private lemma mono_mid {x y z : ℝ} {f : ℝ → ℕ} (hf : Monotone f)
    (h : min x y ≤ z ∧ z ≤ max x y) (he : f x = f y) : f z = f x := by
  have hl := hf h.1
  have hr := hf h.2
  rw [hf.map_min,he,min_self] at hl
  rw [hf.map_max,he,max_self] at hr
  exact (le_antisymm hr hl).trans he.symm

lemma rank_closed (P : Finset Pt) (m : ℕ) (i : Pt) (r : ℕ) :
    BlockerClosed P (rankGroup P m i r) := by
  refine ⟨(filter_subset _ _).trans (filter_subset _ _),?_⟩
  intro j hj k hk l hl hseg
  obtain ⟨hj,ej⟩ := mem_filter.mp hj
  obtain ⟨hk,ek⟩ := mem_filter.mp hk
  obtain ⟨hj,hx⟩ := mem_filter.mp hj
  obtain ⟨hk,hy⟩ := mem_filter.mp hk
  obtain ⟨t,ht,ht',hpos⟩ := mem_openSegment_iff'.mp hseg
  have hmix : (1-t+t)*X P l = (1-t)*X P j + t*X P k := by
    rw [hpos,X_mix]; ring
  have hxb := mix_min_max (sub_pos.mpr ht') ht hmix
  have hx' := (lt_min hx hy).trans_le hxb.1
  have hr : min (R P j) (R P k) ≤ R P l ∧ R P l ≤ max (R P j) (R P k) := by
    rcases le_total (X P j) (X P k) with h|h
    · rw [min_eq_left h,max_eq_right h] at hxb
      exact ⟨(min_le_left _ _).trans (rank_mono_X hj hl hxb.1),
        (rank_mono_X hl hk hxb.2).trans (le_max_right _ _)⟩
    · rw [min_eq_right h,max_eq_left h] at hxb
      exact ⟨(min_le_right _ _).trans (rank_mono_X hk hl hxb.1),
        (rank_mono_X hl hj hxb.2).trans (le_max_left _ _)⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hx'⟩,
    (mono_mid (bin_mono m) hr (ej.trans ek.symm)).trans ej⟩

lemma sum_groups (P : Finset Pt) (m : ℕ) (i : Pt) (f : Pt → ℝ) :
    (∑ r ∈ range (m+1), ∑ j ∈ rankGroup P m i r, f j) = ∑ j ∈ Sweep.partners P i, f j := by
  apply sum_fiberwise_of_maps_to (g := fun j => bin m (R P j)) _ f
  intro j hj
  exact mem_range.mpr (Nat.lt_succ_of_le (bin_le _ (R_le (mem_filter.mp hj).1)))

end
end BLBC.Sweep.Manuscript.First
