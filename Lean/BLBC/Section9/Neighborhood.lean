import BLBC.Section9.Foot

/-!
# A uniform count of the labels on which two cuts differ
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

variable {P : Finset Pt} {a b k q : Pt} {L : ℕ} {R : ℝ}

lemma segment_bound (ha : ‖zoom P.card a q‖ ≤ R) (hb : ‖zoom P.card b q‖ ≤ R)
    {x : Pt} (hx : x ∈ segment ℝ a b) : ‖zoom P.card x q‖ ≤ R := by
  obtain ⟨s,t,hs,ht,he,rfl⟩ := hx
  have h : zoom P.card (s • a + t • b) q = s • zoom P.card a q + t • zoom P.card b q := by
    unfold zoom
    rw [show s • a + t • b - q = s • (a-q) + t • (b-q) by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul],smul_add,
      smul_comm (P.card:ℝ) s,smul_comm (P.card:ℝ) t]
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hs,Real.norm_of_nonneg ht]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)).trans
    (by rw [← add_mul,he,one_mul])

lemma change_hit (hx : InjOn Prod.fst (P : Set Pt)) (hn : 2 ≤ P.card)
    (hs : ∀ p ∈ P, p ∈ square) (hl : LineBound P L)
    (ha : ‖zoom P.card (foot P a) q‖ ≤ R) (hb : ‖zoom P.card (foot P b) q‖ ≤ R)
    (hk : k ∈ changes P a b) :
    ∃ p ∈ hits P (pairs P) (closedBall 0 (R+L)) q, k = p.1 ∨ k = p.2 := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
  obtain ⟨p,hp,he,z,hz,hz'⟩ := crossing hx hn h₁ (foot_repr hx hn a) (foot_repr hx hn b) h₂
  refine ⟨p,mem_filter.mpr ⟨hp,?_⟩,he⟩
  rw [mem_closedBall,dist_zero_right,site,zoom_norm]
  have hc : 0 < (P.card:ℝ) := by exact_mod_cast (by omega : 0 < P.card)
  have hd := (le_div_iff₀' hc).mp (cell_distance hs hl hz')
  have hu := segment_bound ha hb hz
  rw [zoom_norm] at hu
  rw [dist_comm] at hd
  exact (mul_le_mul_of_nonneg_left (dist_triangle _ z q) hc.le).trans
    (by rw [mul_add,add_comm R]; exact add_le_add hd hu)

theorem changes_card (hx : InjOn Prod.fst (P : Set Pt)) (hn : 2 ≤ P.card)
    (hs : ∀ p ∈ P, p ∈ square) (hl : LineBound P L)
    (ha : ‖zoom P.card (foot P a) q‖ ≤ R) (hb : ‖zoom P.card (foot P b) q‖ ≤ R) :
    (changes P a b).card ≤ 2 * (hits P (pairs P) (closedBall 0 (R+L)) q).card := by
  let H := hits P (pairs P) (closedBall 0 (R+L)) q
  have h : changes P a b ⊆ H.image Prod.fst ∪ H.image Prod.snd := by
    intro k hk
    obtain ⟨p,hp,he|he⟩ := change_hit hx hn hs hl ha hb hk
    · exact mem_union_left _ (mem_image.mpr ⟨p,hp,he.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨p,hp,he.symm⟩)
  rw [two_mul]
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

end
end BLBC.Sweep.Layers

