import BLBC.Section7.Minimize

/-!
# The normalized motion and its two quantile bounds
-/
namespace BLBC.Sweep
open Finset Classical
noncomputable section

variable {P S : Finset Pt} {w : Pt → Pt} {L t Δ B k : ℕ} {D : SimpleGraph Pt}

def Quantile (P : Finset Pt) (w : Pt → Pt) (k : ℕ) : Prop :=
  k ≤ (P.filter fun p => ‖w p‖ ≤ 1).card ∧
  ∀ M, (P.filter fun p => ‖w p - asField M p‖ < 1).card < k

lemma motion_scale (hw : IsMotion P w) (a : ℝ) : IsMotion P (a • w) := by
  intro i hi j hj p hp u hu hv he
  have hh := hw i hi j hj p hp u hu hv he
  simp only [Pi.smul_apply,det2,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] at hh ⊢
  linear_combination a * hh

theorem residual_pos (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P D)
    (hw : IsMotion P w) (hne : ¬ IsProjectiveOn P w) (hS : S ⊆ P)
    (hbig : B * ((L + 1) * (P.card - S.card) + L + 2*Δ + 2) ≤ P.card - 1) (M : Mat) :
    0 < maxResidual S w M := by
  by_contra! he
  have hzero : ∀ p ∈ P, p ∉ P \ S → (w - asField M) p = 0 := by
    intro p hp h
    have hs : p ∈ S := by simpa [hp] using h
    exact norm_le_zero_iff.mp ((residual_le hs w M).trans he)
  have hv := motion_eq_zero_of_few_nonzero hB hb ha (hw.sub (field_motion P M)) hzero
    (by rwa [card_sdiff_of_subset hS])
  exact hne (projective_iff_matrix.mpr ⟨M,fun p hp => sub_eq_zero.mp (hv p hp)⟩)

lemma rescaled_residual (w : Pt → Pt) (M N : Mat) (p : Pt) {r : ℝ} (hr : 0 < r) :
    ‖(r⁻¹ • (w - asField M)) p - asField N p‖ < 1 ↔
      ‖w p - asField (M + r • N) p‖ < r := by
  have he : w p - asField (M + r • N) p =
      r • ((r⁻¹ • (w - asField M)) p - asField N p) := by
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_sub,
      smul_inv_smul₀ hr.ne']
    abel
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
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
    change ‖r⁻¹ • (w p - asField M p)‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
    exact residual_le hp w M
  · intro N
    by_contra! hn
    obtain ⟨T,hT⟩ := powersetCard_nonempty.mpr hn
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hT
    apply (hmin _ (hsub.trans (filter_subset _ _)) hcard (M + r • N)).not_gt
    exact residual_lt hr fun p hp =>
      (rescaled_residual w M N p hr).mp (mem_filter.mp (hsub hp)).2

lemma Quantile.nonprojective (hv : Quantile P w k) : ¬ IsProjectiveOn P w := by
  intro he
  obtain ⟨M,hM⟩ := projective_iff_matrix.mp he
  apply (hv.2 M).not_ge
  refine hv.1.trans (card_le_card ?_)
  intro p hp
  have h := (mem_filter.mp hp).1
  have he' : w p = asField M p := hM p h
  exact mem_filter.mpr ⟨h,by rw [he',sub_self,norm_zero]; norm_num⟩

end
end BLBC.Sweep
