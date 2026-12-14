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


end
end BLBC.Sweep
