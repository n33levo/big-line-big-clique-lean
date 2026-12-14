import BLBC.Section6.Incidence
import BLBC.Statement
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Transferring line bounds, deleted edges and surviving cliques
-/
namespace BLBC.Sweep
open Finset Set Classical
noncomputable section

lemma collinear_det {S : Set Pt} (hc : Collinear ℝ S)
    {i j k : Pt} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) : det2 (j-i) (k-i) = 0 := by
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem hi).mp hc
  obtain ⟨a,ha⟩ := hv _ hj
  obtain ⟨b,hb⟩ := hv _ hk
  rw [ha,hb,vadd_eq_add,vadd_eq_add,add_sub_cancel_right,add_sub_cancel_right,
    det2_smul_left,det2_smul_right,det2_self,mul_zero,mul_zero]

variable {Q : Finset Pt} {M : Mat} {d : Pt → ℝ} {f g : Pt → Pt}

lemma ChartOn.collinear (h : ChartOn Q M d f) {S : Finset Pt}
    (hs : S ⊆ Q) (hc : Collinear ℝ (f '' (S : Set Pt))) : Collinear ℝ (S : Set Pt) := by
  rcases le_or_gt S.card 1 with h₁|h₁
  · exact collinear_of_card_le_one h₁
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp h₁
  apply collinear_of_det2 (p := i) (v := j-i) hi (sub_ne_zero.mpr hij.symm)
  intro k hk
  exact h.det_zero (hs hi) (hs hj) (hs hk) (collinear_det hc
    ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ ⟨k,hk,rfl⟩)

lemma inverse_image (hg : LeftInvOn g f (Q : Set Pt)) {S : Finset Pt} (hs : S ⊆ Q.image f) :
    S.image g ⊆ Q ∧ (S.image g).card = S.card ∧ f '' (↑(S.image g) : Set Pt) = ↑S := by
  have h : ∀ q ∈ S, g q ∈ Q ∧ f (g q) = q := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (hs hq)
    rw [hg hp]
    exact ⟨hp,rfl⟩
  refine ⟨?_,card_image_of_injOn ?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (h q hq).1
  · intro i hi j hj he
    exact (h i hi).2.symm.trans ((congrArg f he).trans (h j hj).2)
  · ext p
    simp only [coe_image,Set.mem_image]
    constructor
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
      rw [(h q hq).2]
      exact hq
    · exact fun hp => ⟨_,⟨p,hp,rfl⟩,(h p hp).2⟩

theorem ChartOn.admissible {L t Δ : ℕ} {D : SimpleGraph Pt}
    (h : ChartOn Q M d f) (hg : LeftInvOn g f (Q : Set Pt)) (ha : Admissible L t Δ Q D) :
    Admissible L t Δ (Q.image f) (D.comap g) := by
  refine ⟨?_,?_,?_⟩
  · intro S hs hc
    obtain ⟨hsub,he,hi⟩ := inverse_image hg hs
    rw [← he]
    exact ha.1 _ hsub (h.collinear hsub (hi.symm ▸ hc))
  · intro p hp S hs hadj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨hsub,he,_⟩ := inverse_image hg hs
    rw [← he]
    apply ha.2.1 _ (show g (f i) ∈ Q by rw [hg hi]; exact hi) _ hsub
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact hadj _ hq
  · rintro ⟨S,⟨hs,hcl⟩,hcard⟩
    obtain ⟨hsub,he,_⟩ := inverse_image hg hs
    apply ha.2.2
    refine ⟨S.image g,⟨hsub,?_⟩,he.trans hcard⟩
    intro i hi j hj hij
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    obtain ⟨hvis,hdel⟩ := hcl u hu v hv (fun e => hij (congrArg g e))
    refine ⟨?_,hdel⟩
    obtain ⟨i,hi',rfl⟩ := mem_image.mp (hs hu)
    obtain ⟨j,hj',rfl⟩ := mem_image.mp (hs hv)
    rw [hg hi',hg hj']
    exact fun k hk hseg => hvis (f k) (mem_image_of_mem _ hk) ((h.segment hi' hj' hk).mpr hseg)

end
end BLBC.Sweep
