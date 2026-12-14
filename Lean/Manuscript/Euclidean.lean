import Manuscript.BlockerPairs
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! §8. The Euclidean normalization on velocities, with the same ceiling
and the same exceptional fraction as in the projected-coordinate proof. -/
namespace BLBC.Sweep.Manuscript.Euclidean
open Matrix Finset Metric Classical
noncomputable section
set_option maxHeartbeats 1000000
def E := (WithLp.linearEquiv 2 ℝ Pt).symm

lemma norm_sq (p : Pt) : ‖E p‖^2 = p.1^2+p.2^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, Real.norm_eq_abs,sq_abs,sq_abs]
  rfl

def onLabels (S : Finset Pt) : Mat →ₗ[ℝ] (↥S → WithLp 2 Pt) where
  toFun M i := E (asField M i.val)
  map_add' M N := by funext i; simp
  map_smul' r M := by funext i; simp

def maxResidual (S : Finset Pt) (w : Pt → Pt) (M : Mat) :=
  ‖(fun i : ↥S => E (w i.val)) - onLabels S M‖

lemma residual_le {S : Finset Pt} {p : Pt} (hp : p ∈ S) (w : Pt → Pt) (M : Mat) :
    ‖E (w p - asField M p)‖ ≤ maxResidual S w M :=
  norm_le_pi_norm ((fun i : ↥S => E (w i.val)) - onLabels S M) ⟨p,hp⟩

lemma residual_lt {S : Finset Pt} {w : Pt → Pt} {M : Mat} {r : ℝ} (hr : 0 < r)
    (h : ∀ p ∈ S, ‖E (w p - asField M p)‖ < r) : maxResidual S w M < r :=
  (pi_norm_lt_iff hr).mpr (fun i => h _ i.property)

theorem minimize_fixed (S : Finset Pt) (w : Pt → Pt) :
    ∃ M, ∀ N, maxResidual S w M ≤ maxResidual S w N := by
  let V := LinearMap.range (onLabels S)
  let v := fun i : ↥S => E (w i.val)
  obtain ⟨u,hu,he⟩ := exists_mem_closure_infDist_eq_dist
    (s := (V : Set (↥S → WithLp 2 Pt))) ⟨0,V.zero_mem⟩ v
  rw [V.isClosed_of_finiteDimensional.closure_eq] at hu
  obtain ⟨M,rfl⟩ := hu
  refine ⟨M,fun N => ?_⟩
  have h := infDist_le_dist_of_mem (x := v) (s := (V : Set (↥S → WithLp 2 Pt)))
    (show onLabels S N ∈ V from ⟨N,rfl⟩)
  rw [he,dist_eq_norm,dist_eq_norm] at h
  exact h

theorem minimize_quantile (P : Finset Pt) (w : Pt → Pt) {k : ℕ} (hk : k ≤ P.card) :
    ∃ S ⊆ P, S.card = k ∧ ∃ M, ∀ T ⊆ P, T.card = k → ∀ N,
      maxResidual S w M ≤ maxResidual T w N := by
  choose M hM using fun S => minimize_fixed S w
  obtain ⟨S,hs,hmin⟩ := (P.powersetCard k).exists_min_image (fun S => maxResidual S w (M S))
    (powersetCard_nonempty.mpr hk)
  exact ⟨S,(mem_powersetCard.mp hs).1,(mem_powersetCard.mp hs).2,M S,
    fun T hT ht N => (hmin _ (mem_powersetCard.mpr ⟨hT,ht⟩)).trans (hM T N)⟩

variable {P S : Finset Pt} {w : Pt → Pt} {L t Δ B k : ℕ} {D : SimpleGraph Pt} {η : ℝ}

def Quantile (P : Finset Pt) (w : Pt → Pt) (k : ℕ) : Prop :=
  k ≤ (P.filter fun p => ‖E (w p)‖ ≤ 1).card ∧
  ∀ M, (P.filter fun p => ‖E (w p - asField M p)‖ < 1).card < k

theorem residual_pos (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P D)
    (hw : IsMotion P w) (hne : ¬ IsProjectiveOn P w) (hS : S ⊆ P)
    (hbig : B * ((L + 1) * (P.card - S.card) + L + 2*Δ + 2) ≤ P.card - 1) (M : Mat) :
    0 < maxResidual S w M := by
  by_contra! he
  have hzero : ∀ p ∈ P, p ∉ P \ S → (w - asField M) p = 0 := by
    intro p hp h
    have hs : p ∈ S := by simpa [hp] using h
    exact E.map_eq_zero_iff.mp (norm_le_zero_iff.mp ((residual_le hs w M).trans he))
  have hv := motion_eq_zero_of_few_nonzero hB hb ha (hw.sub (field_motion P M)) hzero
    (by rwa [card_sdiff_of_subset hS])
  exact hne (projective_iff_matrix.mpr ⟨M,fun p hp => sub_eq_zero.mp (hv p hp)⟩)

lemma rescaled_residual (w : Pt → Pt) (M N : Mat) (p : Pt) {r : ℝ} (hr : 0 < r) :
    ‖E ((r⁻¹ • (w - asField M)) p - asField N p)‖ < 1 ↔
      ‖E (w p - asField (M + r • N) p)‖ < r := by
  have he : w p - asField (M + r • N) p =
      r • ((r⁻¹ • (w - asField M)) p - asField N p) := by
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_sub,
      smul_inv_smul₀ hr.ne']
    abel
  rw [he,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  exact (mul_lt_mul_iff_right₀ hr).symm.trans (by rw [mul_one])

theorem normalize_quantile (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P D)
    (hw : IsMotion P w ∧ ¬ IsProjectiveOn P w) (hk : k ≤ P.card)
    (hbig : B * ((L+1) * (P.card-k) + L + 2*Δ + 2) ≤ P.card - 1) :
    ∃ v, IsMotion P v ∧ Quantile P v k := by
  obtain ⟨S,hS,hk',M,hmin⟩ := minimize_quantile P w hk
  let r := maxResidual S w M
  have hr : 0 < r := residual_pos hB hb ha hw.1 hw.2 hS (by rwa [hk']) M
  let v := r⁻¹ • (w - asField M)
  refine ⟨v,motion_scale (hw.1.sub (field_motion P M)) _,?_,?_⟩
  · rw [← hk']
    apply card_le_card
    intro p hp
    refine mem_filter.mpr ⟨hS hp,?_⟩
    change ‖E (r⁻¹ • (w p - asField M p))‖ ≤ 1
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
    exact residual_le hp w M
  · intro N
    by_contra! hn
    obtain ⟨T,hT⟩ := powersetCard_nonempty.mpr hn
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hT
    apply (hmin _ (hsub.trans (filter_subset _ _)) hcard (M + r • N)).not_gt
    exact residual_lt hr fun p hp =>
      (rescaled_residual w M N p hr).mp (mem_filter.mp (hsub hp)).2

theorem lemma_8_1 (hB : ThmBound L t Δ B) (hb : 0 < B)
    (hη : 0 < η) (he : η < 1/(100*(B:ℝ)*(L+1))) (ha : Admissible L t Δ P D)
    (hw : IsMotion P w ∧ ¬ IsProjectiveOn P w) (hn : 4*B*(L+2*Δ+3) ≤ P.card) :
    ∃ v, IsMotion P v ∧ Quantile P v (orderStat P.card η) :=
  normalize_quantile hB hb ha hw (index_le hη _) (index_big hb hη he hn)

end
end BLBC.Sweep.Manuscript.Euclidean
