import BLBC.Section7.Alignment

/-!
# Many close blocker–partner pairs at each high-velocity anchor
-/
namespace BLBC.Sweep
open Finset Classical
noncomputable section

def narrow (P : Finset Pt) (i v : Pt) (δ : ℝ) := P.filter fun j => j ∈ thin (i,v) δ
def hasNear (P : Finset Pt) (γ : ℝ) (i j : Pt) : Prop :=
  i ≠ j ∧ ∃ s ∈ P, s ∈ openSegment ℝ i j ∧ |s.2-j.2| ≤ γ
def nearPartners (P : Finset Pt) (γ : ℝ) (i : Pt) := P.filter (hasNear P γ i)

variable {P H Z : Finset Pt} {i : Pt} {s : Pt → Pt} {L B Δ t : ℕ}

lemma blocker_line {j b : Pt} (hne : j ≠ i) (hb : b ∈ openSegment ℝ i j) :
    b ≠ i ∧ det2 (b-i) (j-i) = 0 := by
  refine ⟨fun h => ?_,?_⟩
  · rw [h,left_mem_openSegment_iff] at hb
    exact hne hb.symm
  · rw [det2_comm,det2_of_mem_openSegment hb,neg_zero]

lemma bad_blockers (hl : LineBound P L) (hH : H ⊆ P.erase i)
    (hs : ∀ j ∈ H, s j ∈ openSegment ℝ i j) :
    (H.filter fun j => s j ∈ Z).card ≤ L * Z.card := by
  apply card_le_mul_card_image_of_maps_to (f := s) (t := Z)
  · exact fun j hj => (mem_filter.mp hj).2
  intro b _
  by_cases hb : b = i
  · rw [show ((H.filter fun j => s j ∈ Z).filter fun j => s j = b) = ∅ from
      filter_eq_empty_iff.mpr (fun j hj he => (blocker_line
        (mem_erase.mp (hH (mem_filter.mp hj).1)).1 (hs _ (mem_filter.mp hj).1)).1 (he.trans hb))]
    simp
  refine le_trans (card_le_card ?_) (card_on_line_le (a := i) hl (Subset.refl P) (sub_ne_zero.mpr hb))
  intro j hj
  obtain ⟨hj',he⟩ := mem_filter.mp hj
  have hh := (mem_filter.mp hj').1
  have hu := mem_erase.mp (hH hh)
  rw [← he]
  exact mem_filter.mpr ⟨hu.2,(blocker_line hu.1 (hs _ hh)).2⟩

lemma partner_arith {n m g z u : ℕ} (hb : 0 < B) (hn : 8*(B*(2*Δ+2)+1) ≤ n)
    (hm : (n-1)/B ≤ m + 2*Δ + 1) (hl : m ≤ g + z + L*z + u)
    (hz : 200*(B*((L+1)*z)) ≤ n) (hu : 4*B*u ≤ n) : n ≤ 2*B*g := by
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
    (hw : IsMotion P w) (hquant : Quantile P w (cutoff B L P.card))
    (hd : 0 < δ) (hg : 0 < γ) (hi : i ∈ P) (hbig : 4/(γ*δ) < ‖w i‖)
    (hstrip : 4*B*(narrow P i (unitV (w i)) δ).card ≤ P.card) :
    P.card ≤ 2*B*(nearPartners P γ i).card := by
  obtain ⟨H,hH,hvis,hcard⟩ := many_hidden_partners hB hb ha hi
  have hblk : ∀ j ∈ H, ∃ b ∈ P, b ∈ openSegment ℝ i j := by
    intro j hj
    simpa [Visible] using hvis j hj
  choose! s hs hs' using hblk
  let Z := largeVel P w
  let U := narrow P i (unitV (w i)) δ
  let F := H.filter fun j => s j ∈ Z
  have hbad : F.card ≤ L * Z.card := bad_blockers ha.1 hH hs'
  have hsub : H ⊆ nearPartners P γ i ∪ Z ∪ F ∪ U := by
    intro j hj
    obtain ⟨hne,hp⟩ := mem_erase.mp (hH hj)
    by_cases h₁ : 1 < ‖w j‖
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,h₁⟩)))
    by_cases h₂ : 1 < ‖w (s j)‖
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj,mem_filter.mpr ⟨hs _ hj,h₂⟩⟩))
    by_cases h₃ : j ∈ thin (i,unitV (w i)) δ
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h₃⟩)
    have hh := blocker_height hw hi hp (hs _ hj) (hq _ hi) (hq _ hp) (hs' _ hj)
      (le_of_not_gt h₁) (le_of_not_gt h₂) hd hg hbig h₃
    exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨hp,hne.symm,s j,hs _ hj,hs' _ hj,hh⟩)))
  have hbound : H.card ≤ (nearPartners P γ i).card + Z.card + L*Z.card + U.card := by
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    have h₁ := card_union_le (nearPartners P γ i ∪ Z) F
    have h₂ := card_union_le (nearPartners P γ i) Z
    omega
  exact partner_arith hb hn hcard hbound hquant.few_large hstrip

end
end BLBC.Sweep
