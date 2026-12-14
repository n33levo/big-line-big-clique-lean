import Paper.Paid
import Paper.Multiplicity

/-! Page 22. Choose one spatial test of mass exactly one. Evaluate
the discontinuous mark test on the actual finite configuration. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset BLBC.Sweep.Local.Manuscript
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 400000
variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}
  {P J : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {r : ℕ × ℕ}
open BLBC.Sweep.Manuscript.First
open BLBC.Sweep.Paper
open BLBC.Sweep.Paper renaming rect → rankBox
variable {S : Set Pt} {ω : Process} {φ : ℕ → ℕ}

def mass : ℝ := ∫ x, tent x
def ψ (x : Pt) := tent x / mass

lemma mass_pos : 0 < mass := tent_mass

lemma normalized :
    (∀ x, 0 ≤ ψ x) ∧ HasCompactSupport ψ ∧ (∃ C, LipschitzWith C ψ) ∧
    (∫ x, ψ x) = 1 := by
  refine ⟨fun x => div_nonneg (tent_nn x) mass_pos.le,?_,?_,?_⟩
  · apply (isCompact_closedBall (0:Pt) 2).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hx (by rw [ψ,tent_zero h.le,zero_div])
  · refine ⟨⟨mass⁻¹,inv_nonneg.mpr mass_pos.le⟩,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (tent x / mass) (tent y / mass) ≤ mass⁻¹ * dist x y
    rw [Real.dist_eq, ← sub_div,abs_div,abs_of_pos mass_pos,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by rw [← Real.dist_eq]; exact tent_dist _ _)
      (inv_nonneg.mpr mass_pos.le)
  · unfold ψ
    rw [integral_div]
    exact div_self mass_pos.ne'

def markedWeight (S : Set Pt) (B R : ℕ) (z : Marked) :=
  ψ (shrink R z).1 * ((B:ℝ)⁻¹ * exactTest S B z.2)

def statistic (S : Set Pt) (B R : ℕ) (ω : Process) :=
  (∑ g ∈ box (R*2), ∑ k ∈ Finset.range (size ω g),
    markedWeight S B R (atSlot ω g k)) / (R:ℝ)^2

lemma weight_eq (hb : 0 < B) (S : Set Pt) (R : ℕ) (z : Marked) :
    markedWeight S B R z = ψ (shrink R z).1 *
      (S.indicator (fun _ => (1:ℝ)) (pairAbscissas z.2)) *
        ((B:ℝ)⁻¹ - if flags z.2 then 1 else 0) := by
  have hb' : (B:ℝ) ≠ 0 := by positivity
  unfold markedWeight exactTest pairAbscissas ind
  split <;> field_simp; ring

lemma weight_zero (hr : 0 < R) (S : Set Pt) (B : ℕ) (z : Marked)
    (h : R * 2 < ‖z.1‖) : markedWeight S B R z = 0 := by
  have he : 2 ≤ ‖(shrink R z).1‖ := by
    rw [shrink]
    simp only [norm_smul,norm_inv,Real.norm_natCast,le_inv_mul_iff₀ (by positivity : (0:ℝ) < R)]
    exact h.le
  rw [markedWeight,ψ,tent_zero he,zero_div,zero_mul]

lemma finite_statistic (hs : ∀ x ∈ P, x ∈ square) (hr : 0 < R)
    (D : SimpleGraph Pt) (v : Pt → Pt) (q : Pt) (B : ℕ) (S : Set Pt) :
    statistic S B R (raw P D v q) =
      (∑ i ∈ pairs P, markedWeight S B R (physical P D v q i)) / (R:ℝ)^2 := by
  unfold statistic
  simp_rw [cell_sum hs D v q _ (markedWeight S B R)]
  apply congrArg (· / (R:ℝ)^2)
  exact collapse_cells P q (fun i => markedWeight S B R (physical P D v q i))
    (fun i h => weight_zero hr S B (physical P D v q i) h)

lemma weight_meas (hs : MeasurableSet S) (B R : ℕ) :
    Measurable (markedWeight S B R) := by
  have hψ : Measurable ψ := tent_cont.measurable.div_const _
  have hi : Measurable (fun z : Details => ind S (ends z)) :=
    ((measurable_const (a := (1:ℝ))).indicator hs).comp pairAbscissas_cont.measurable
  have he : Measurable (exactTest S B) :=
    hi.sub ((Measurable.ite markedHidden_meas hi (measurable_const (a := (0:ℝ)))).const_mul (B:ℝ))
  exact (hψ.comp (shrink_cont R).fst.measurable).mul
    ((he.comp measurable_snd).const_mul (B:ℝ)⁻¹)

lemma random_sum {α : Type} [MeasurableSpace α] (N : α → ℕ) (hN : Measurable N)
    (f : α → ℕ → ℝ) (hf : ∀ k, Measurable (fun a => f a k)) :
    Measurable (fun a => ∑ k ∈ Finset.range (N a), f a k) := by
  let G := fun z : α × ℕ => ∑ k ∈ Finset.range z.2, f z.1 k
  have hG : Measurable G := measurable_from_prod_countable_left fun n =>
    Finset.measurable_fun_sum (Finset.range n) fun k _ => hf k
  exact hG.comp (measurable_id.prodMk hN)

lemma sum_meas {F : Marked → ℝ} (hF : Measurable F) (r : ℝ) :
    Measurable (fun ω => ∑ g ∈ box r,
      ∑ k ∈ Finset.range (size ω g), F (atSlot ω g k)) := by
  refine Finset.measurable_fun_sum _ fun g _ => ?_
  exact random_sum _ (size_meas g) (fun ω k => F (atSlot ω g k)) fun k =>
    hF.comp (atSlot_cont g k).measurable

lemma statistic_meas (hs : MeasurableSet S) (B R : ℕ) :
    Measurable (statistic S B R) :=
  (sum_meas (weight_meas hs B R) ((R:ℝ)*2)).div_const ((R:ℝ)^2)

end
end BLBC.Sweep.Local.Paper
