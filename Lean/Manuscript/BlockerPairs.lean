import Manuscript.Quantiles
import BLBC.Section7.Tail

/-! §8.2. Count actual ordered blocker and partner pairs in a closed
distance neighbourhood. The plane carries Lean's product norm. -/
namespace BLBC.Sweep.Manuscript
open Finset Classical
noncomputable section
set_option maxHeartbeats 600000

def close (P : Finset Pt) (γ : ℝ) (j : Pt) := P.filter fun s => dist s j ≤ γ
def hasClose (P : Finset Pt) (γ : ℝ) (i j : Pt) : Prop :=
  i ≠ j ∧ ∃ s ∈ P, s ∈ openSegment ℝ i j ∧ dist s j ≤ γ
def partners (P : Finset Pt) (γ : ℝ) (i : Pt) := P.filter (hasClose P γ i)

variable {P S : Finset Pt} {i j s : Pt} {L t Δ B : ℕ} {γ δ : ℝ} {w : Pt → Pt}

theorem blocker_close (hw : IsMotion P w) (hi : i ∈ P) (hj : j ∈ P) (hs : s ∈ P)
    (hi' : i ∈ square) (hj' : j ∈ square) (he : s ∈ openSegment ℝ i j)
    (hv : ‖w j‖ ≤ 1) (hu : ‖w s‖ ≤ 1) (hd : 0 < δ) (hg : 0 < γ)
    (hbig : 4/(γ*δ) < ‖w i‖) (hoff : j ∉ thin (i,unitV (w i)) δ) :
    dist s j ≤ γ := by
  obtain ⟨t,h₀,h₁,h⟩ := mem_openSegment_iff'.mp he
  have hpos : 0 < ‖w i‖ := lt_trans (by positivity) hbig
  have hl : δ < |det2 (unitV (w i)) (j-i)| :=
    lt_of_not_ge fun hle => hoff ⟨hj',hle⟩
  rw [unitV,det2_smul_left,det2_comm,abs_mul,abs_neg,abs_of_pos (inv_pos.mpr hpos),
    lt_inv_mul_iff₀ hpos] at hl
  have hn := normal_bound hw hi hj hs hi' hj' h₀ h₁ h hv hu
  have hclose : 1-t ≤ γ := by
    by_contra! hgt
    have hstrong := (div_lt_iff₀ (mul_pos hg hd)).mp hbig
    have h₁' := mul_lt_mul_of_pos_left hl hg
    have h₂' := mul_le_mul_of_nonneg_right hgt.le (abs_nonneg (det2 (j-i) (w i)))
    linarith only [hstrong,h₁',h₂',hn]
  have e : s-j = (1-t) • (i-j) := by rw [h]; module
  rw [dist_eq_norm,e,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr h₁)]
  have hu' : ‖i-j‖ ≤ 1 := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff]
    exact ⟨square_diff hi'.1 hj'.1,square_diff hi'.2 hj'.2⟩
  exact (mul_le_of_le_one_right (sub_pos.mpr h₁).le hu').trans hclose

lemma partner_arith {n m g z u : ℕ} (hb : 0 < B) (hn : 8*(B*(2*Δ+2)+1) ≤ n)
    (hm : (n-1)/B ≤ m + 2*Δ + 1) (hl : m ≤ g + z + L*z + u)
    (hz : 100*(B*((L+1)*z)) ≤ n) (hu : 4*B*u ≤ n) : n ≤ 2*B*g := by
  have h₁ : n-1 < (m+2*Δ+1+1)*B := (Nat.div_lt_iff_lt_mul hb).mp (by omega)
  have h₂ : n ≤ B*g + B*((L+1)*z) + B*u + B*(2*Δ+2) + 1 := by
    have h₃ : n ≤ (m+2*Δ+1+1)*B+1 := by omega
    refine h₃.trans ?_
    calc
      _ ≤ (g + z + L*z + u+2*Δ+1+1)*B+1 := by gcongr
      _ = _ := by ring
  rw [mul_assoc] at hu ⊢
  omega

theorem many_partners {D : SimpleGraph Pt} {w : Pt → Pt} {δ γ : ℝ}
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P D)
    (hn : 8*(B*(2*Δ+2)+1) ≤ P.card) (hq : ∀ p ∈ P, p ∈ square)
    (hw : IsMotion P w) (hfew : 100*(B*((L+1)*(largeVel P w).card)) ≤ P.card)
    (hd : 0 < δ) (hg : 0 < γ) (hi : i ∈ P) (hbig : 4/(γ*δ) < ‖w i‖)
    (hstrip : 4*B*(narrow P i (unitV (w i)) δ).card ≤ P.card) :
    P.card ≤ 2*B*(partners P γ i).card := by
  obtain ⟨H,hH,hvis,hcard⟩ := many_hidden_partners hB hb ha hi
  have hblk : ∀ j ∈ H, ∃ b ∈ P, b ∈ openSegment ℝ i j := by
    intro j hj
    simpa [Visible] using hvis j hj
  choose! s hs hs' using hblk
  let Z := largeVel P w
  let U := narrow P i (unitV (w i)) δ
  let F := H.filter fun j => s j ∈ Z
  have hbad : F.card ≤ L * Z.card := bad_blockers ha.1 hH hs'
  have hsub : H ⊆ partners P γ i ∪ Z ∪ F ∪ U := by
    intro j hj
    obtain ⟨hne,hp⟩ := mem_erase.mp (hH hj)
    by_cases h₁ : 1 < ‖w j‖
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,h₁⟩)))
    by_cases h₂ : 1 < ‖w (s j)‖
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj,mem_filter.mpr ⟨hs _ hj,h₂⟩⟩))
    by_cases h₃ : j ∈ thin (i,unitV (w i)) δ
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h₃⟩)
    have hh := blocker_close hw hi hp (hs _ hj) (hq _ hi) (hq _ hp) (hs' _ hj)
      (le_of_not_gt h₁) (le_of_not_gt h₂) hd hg hbig h₃
    exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨hp,hne.symm,s j,hs _ hj,hs' _ hj,hh⟩)))
  have hbound : H.card ≤ (partners P γ i).card + Z.card + L*Z.card + U.card := by
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    have h₁ := card_union_le (partners P γ i ∪ Z) F
    have h₂ := card_union_le (partners P γ i) Z
    omega
  exact partner_arith hb hn hcard hbound hfew hstrip

lemma count_at_partner (hl : LineBound P L) (hS : S ⊆ P) :
    (S.filter fun i => hasClose P γ i j).card ≤ L * (close P γ j).card := by
  let H := S.filter fun i => hasClose P γ i j
  have hsub : H ⊆ P.erase j := by
    intro i hi
    obtain ⟨hi',hne,_⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨hne,hS hi'⟩
  have hex : ∀ i ∈ H, ∃ s ∈ P, s ∈ openSegment ℝ i j ∧ dist s j ≤ γ :=
    fun i hi => (mem_filter.mp hi).2.2
  choose! s hs h using hex
  have hseg : ∀ i ∈ H, s i ∈ openSegment ℝ j i :=
    fun i hi => by rw [openSegment_symm]; exact (h i hi).1
  have hm : H.filter (fun i => s i ∈ close P γ j) = H := by
    apply filter_true_of_mem
    intro i hi
    refine mem_filter.mpr ⟨hs i hi,(h i hi).2⟩
  exact (show H.card ≤ _ from hm ▸ bad_blockers (Z := close P γ j) hl hsub hseg)

lemma count_swap (S P : Finset Pt) (γ : ℝ) :
    (∑ i ∈ S, (partners P γ i).card) =
    ∑ j ∈ P, (S.filter fun i => hasClose P γ i j).card := by
  simp only [partners,Finset.card_filter]
  exact sum_comm


theorem eq_8_2 {D : SimpleGraph Pt} {w : Pt → Pt}
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P D)
    (hn : 8*(B*(2*Δ+2)+1) ≤ P.card) (hq : ∀ p ∈ P, p ∈ square)
    (hw : IsMotion P w) (hfew : 100*(B*((L+1)*(largeVel P w).card)) ≤ P.card)
    (hd : 0 < δ) (hg : 0 < γ)
    (hs : ∀ i ∈ P, ∀ v : Pt, ‖v‖ = 1 → 4*B*(narrow P i v δ).card ≤ P.card)
    : (fast P w (4/(γ*δ))).card * P.card ≤
      2*B*L*((P ×ˢ P).filter fun z => dist z.1 z.2 ≤ γ).card := by
  let S := fast P w (4/(γ*δ))
  have hsub : S ⊆ P := filter_subset _ _
  have hlow : S.card * P.card ≤ 2*B * ∑ i ∈ S, (partners P γ i).card := by
    rw [mul_sum,← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨hi',hbig⟩ := mem_filter.mp hi
    exact many_partners hB hb ha hn hq hw hfew hd hg hi' hbig
      (hs i hi' _ (unitV_norm (lt_trans (by positivity) hbig)))
  apply hlow.trans
  rw [count_swap, Nat.mul_assoc (2*B) L]
  have he : ((P ×ˢ P).filter fun z => dist z.1 z.2 ≤ γ).card =
      ∑ j ∈ P, (close P γ j).card := by
    simp only [close,card_filter,sum_product]
    exact sum_comm
  rw [he, Finset.mul_sum _ _ L]
  exact Nat.mul_le_mul_left _ (sum_le_sum (fun j _ => count_at_partner (j := j) (γ := γ) ha.1 hsub))

theorem eq_8_2_for_eta {η : ℝ} {D : SimpleGraph Pt}
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P D)
    (hn : 8*(B*(2*Δ+2)+1) ≤ P.card) (hq : ∀ p ∈ P, p ∈ square)
    (hη : 0 < η) (he : η < 1/(100*(B:ℝ)*(L+1)))
    (hw : IsMotion P w) (hq' : Quantile P w (orderStat P.card η)) (hd : 0 < δ) (hg : 0 < γ)
    (hs : ∀ i ∈ P, ∀ v : Pt, ‖v‖ = 1 → 4*B*(narrow P i v δ).card ≤ P.card) :
    (fast P w (4/(γ*δ))).card * P.card ≤
      2*B*L*((P ×ˢ P).filter fun z => dist z.1 z.2 ≤ γ).card := by
  apply eq_8_2 hB hb ha hn hq hw _ hd hg hs
  have htot := card_filter_add_card_filter_not (s := P) (p := fun p => ‖w p‖ ≤ 1)
  simp only [not_le] at htot
  have h := hq'.1
  refine le_trans ?_ (arithmetic hb hη he P.card)
  have hle : (largeVel P w).card ≤ P.card - orderStat P.card η := by unfold largeVel; omega
  gcongr

end
end BLBC.Sweep.Manuscript
