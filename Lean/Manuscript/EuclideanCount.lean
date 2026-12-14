import Manuscript.Euclidean

/-! Page 17. Equation (8.2) in the Euclidean norm, using the determinant
bound |det(u,v)| ≤ |u| |v| and the squared diameter two of the square. -/
namespace BLBC.Sweep.Manuscript.Euclidean
open Finset Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2500

def largeVel (P : Finset Pt) (w : Pt → Pt) := P.filter fun i => 1 < ‖E (w i)‖
def fast (P : Finset Pt) (w : Pt → Pt) (K : ℝ) := P.filter fun i => K < ‖E (w i)‖
def unitV (v : Pt) := ‖E v‖⁻¹ • v

lemma unitV_norm {v : Pt} (h : 0 < ‖E v‖) : ‖E (unitV v)‖ = 1 := by
  rw [unitV,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

lemma det_norm (x y : Pt) : |det2 x y| ≤ ‖E x‖ * ‖E y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,norm_sq,norm_sq,det2]
  nlinarith [sq_nonneg (x.1*y.1+x.2*y.2)]

def close (P : Finset Pt) (γ : ℝ) (j : Pt) := P.filter fun s => dist (E s) (E j) ≤ γ
def hasClose (P : Finset Pt) (γ : ℝ) (i j : Pt) : Prop :=
  i ≠ j ∧ ∃ s ∈ P, s ∈ openSegment ℝ i j ∧ dist (E s) (E j) ≤ γ
def partners (P : Finset Pt) (γ : ℝ) (i : Pt) := P.filter (hasClose P γ i)

variable {P S : Finset Pt} {i j s : Pt} {L t Δ B : ℕ} {γ δ : ℝ} {w : Pt → Pt}

theorem blocker_close (hw : IsMotion P w) (hi : i ∈ P) (hj : j ∈ P) (hs : s ∈ P)
    (hi' : i ∈ square) (hj' : j ∈ square) (he : s ∈ openSegment ℝ i j)
    (hv : ‖E (w j)‖ ≤ 1) (hu : ‖E (w s)‖ ≤ 1) (hd : 0 < δ) (hg : 0 < γ)
    (hbig : 4/(γ*δ) < ‖E (w i)‖) (hoff : j ∉ thin (i,unitV (w i)) δ) :
    dist (E s) (E j) ≤ γ := by
  obtain ⟨t,h₀,h₁,h⟩ := mem_openSegment_iff'.mp he
  have hpos : 0 < ‖E (w i)‖ := lt_trans (by positivity) hbig
  have hl : δ < |det2 (unitV (w i)) (j-i)| :=
    lt_of_not_ge fun hle => hoff ⟨hj',hle⟩
  rw [unitV,det2_smul_left,det2_comm,abs_mul,abs_neg,abs_of_pos (inv_pos.mpr hpos),
    lt_inv_mul_iff₀ hpos] at hl
  have hh := hw i hi j hj s hs t h₀ h₁ h
  rw [det2_sub_right,det2_sub_right,det2_smul_right,det2_smul_right] at hh
  have e : (1-t) * det2 (j-i) (w i) = det2 (j-i) (w s) - t * det2 (j-i) (w j) := by
    linarith only [hh]
  have hn : (1-t) * |det2 (j-i) (w i)| ≤ 2 * ‖E (j-i)‖ := by
    rw [← abs_of_pos (sub_pos.mpr h₁),← abs_mul,e]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos h₀,two_mul]
    refine add_le_add ((det_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)) ?_
    exact (mul_le_of_le_one_left (abs_nonneg _) h₁.le).trans
      ((det_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv))
  have hdia : ‖E (j-i)‖^2 ≤ 2 := by
    rw [norm_sq,Prod.fst_sub,Prod.snd_sub]
    nlinarith [sq_le_sq.mpr (by simpa using square_diff hj'.1 hi'.1 : |j.1-i.1| ≤ |(1:ℝ)|),
      sq_le_sq.mpr (by simpa using square_diff hj'.2 hi'.2 : |j.2-i.2| ≤ |(1:ℝ)|)]
  have es : s-j = (1-t) • (i-j) := by rw [h]; module
  rw [dist_eq_norm,← map_sub,es,map_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr h₁),← neg_sub j i,map_neg,norm_neg]
  by_contra! hgt
  have hstrong := (div_lt_iff₀ (mul_pos hg hd)).mp hbig
  have h₁' := mul_lt_mul_of_pos_left hl hg
  have h₂' := mul_le_mul_of_nonneg_right hgt.le (abs_nonneg (det2 (j-i) (w i)))
  have h₃' := mul_le_mul_of_nonneg_right hn (norm_nonneg (E (j-i)))
  linarith only [hstrong,h₁',h₂',h₃',hdia]

theorem many_partners {D : SimpleGraph Pt} {w : Pt → Pt} {δ γ : ℝ}
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P D)
    (hn : 8*(B*(2*Δ+2)+1) ≤ P.card) (hq : ∀ p ∈ P, p ∈ square)
    (hw : IsMotion P w) (hfew : 100*(B*((L+1)*(largeVel P w).card)) ≤ P.card)
    (hd : 0 < δ) (hg : 0 < γ) (hi : i ∈ P) (hbig : 4/(γ*δ) < ‖E (w i)‖)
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
    by_cases h₁ : 1 < ‖E (w j)‖
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,h₁⟩)))
    by_cases h₂ : 1 < ‖E (w (s j))‖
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
  have hex : ∀ i ∈ H, ∃ s ∈ P, s ∈ openSegment ℝ i j ∧ dist (E s) (E j) ≤ γ :=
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
    (hs : ∀ i ∈ P, ∀ v : Pt, ‖E v‖ = 1 → 4*B*(narrow P i v δ).card ≤ P.card)
    : (fast P w (4/(γ*δ))).card * P.card ≤
      2*B*L*((P ×ˢ P).filter fun z => dist (E z.1) (E z.2) ≤ γ).card := by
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
  have he : ((P ×ˢ P).filter fun z => dist (E z.1) (E z.2) ≤ γ).card =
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
    (hs : ∀ i ∈ P, ∀ v : Pt, ‖E v‖ = 1 → 4*B*(narrow P i v δ).card ≤ P.card) :
    (fast P w (4/(γ*δ))).card * P.card ≤
      2*B*L*((P ×ˢ P).filter fun z => dist (E z.1) (E z.2) ≤ γ).card := by
  apply eq_8_2 hB hb ha hn hq hw _ hd hg hs
  have htot := card_filter_add_card_filter_not (s := P) (p := fun p => ‖E (w p)‖ ≤ 1)
  simp only [not_le] at htot
  have h := hq'.1
  refine le_trans ?_ (arithmetic hb hη he P.card)
  have hle : (largeVel P w).card ≤ P.card - orderStat P.card η := by unfold largeVel; omega
  gcongr

end
end BLBC.Sweep.Manuscript.Euclidean
