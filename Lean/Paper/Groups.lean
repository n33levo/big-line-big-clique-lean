import Manuscript.Adjacent

/-! Page 27. Keep the strict multiplicity conclusion of Lemma 12.4
before using the weaker non-strict bound required by Lemma 4.1. -/
namespace BLBC.Sweep.Layers.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 650000
open Local Second BLBC.Sweep.Layers.Manuscript

theorem lemma_12_4 {L t Δ B : ℕ} {P S : Finset Pt} {D : SimpleGraph Pt}
    {x : Pt → ℝ} (hB : ThmBound L t Δ B) (ha : Admissible L t Δ P D)
    (hc : BlockerClosed P S)
    (hd : ∀ i ∈ S, ∃ j ∈ S, x j ≠ x i)
    (hg : ∀ i ∈ S, BlockerClosed P (S.filter fun j => x j = x i))
    (hs : ∀ p ∈ S, ∀ i ∈ S, Adjacent S x (x p) (x i) → Visible P p i ∧ ¬ D.Adj p i)
    (i : Pt) (hi : i ∈ S) : (S.filter fun j => x j = x i).card < B := by
  obtain ⟨j,hj,hne⟩ := hd i hi
  have hJ : (S.filter fun j => x j ≠ x i).Nonempty := ⟨j,mem_filter.mpr ⟨hj,hne⟩⟩
  obtain ⟨p,hp,hp'⟩ := adjacent_exists (S := S) (x := x) (u := x i) hJ
  apply card_lt_of_surv hB ha (hg i hi) (hc.1 hp) (fun h => hp'.1 (mem_filter.mp h).2)
  intro k hk
  obtain ⟨hk',he⟩ := mem_filter.mp hk
  exact hs p hp k hk' (by rw [he]; exact hp')

theorem lift_of_segments {L t Δ B : ℕ} {P S : Finset Pt} {D : SimpleGraph Pt}
    {x H V : Pt → ℝ} (hB : ThmBound L t Δ B) (ha : Admissible L t Δ P D)
    (hc : BlockerClosed P S)
    (hspan : ¬ Collinear ℝ ((fun i => ((x i,H i) : Pt)) '' (S : Set Pt)))
    (hseg : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ P, k ∈ openSegment ℝ i j →
      ((x k,H k) : Pt) ∈ segment ℝ ((x i,H i) : Pt) (x j,H j))
    (hnd : ∀ i ∈ S, ∀ j ∈ S, x i ≠ x j → ¬ D.Adj i j)
    (hopen : ∀ i ∈ S, ∀ j ∈ S, x i ≠ x j → ∀ k ∈ P, k ∈ openSegment ℝ i j →
      ((x k,H k,V k) : Pt3) ∈ openSegment ℝ ((x i,H i,V i) : Pt3) (x j,H j,V j)) :
    LiftHyp L t Δ B P D S x H V := by
  refine ⟨hB,ha,hc,hspan,hseg,?_,fun i hi j hj h _ => hnd i hi j hj h,hopen⟩
  intro i hi T hT he
  apply (Finset.card_le_card (show T ⊆ S.filter fun j => x j = x i from
    fun j hj => mem_filter.mpr ⟨hT hj,he j hj⟩)).trans
  apply le_of_lt
  refine lemma_12_4 hB ha hc ?_ ?_ ?_ i hi

  · intro a _
    by_contra! h
    apply hspan
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨(x a,0),(0,1),?_⟩
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨H j,by simp [vadd_eq_add,h j hj]⟩
  · intro i _
    refine ⟨fun j hj => hc.1 (mem_filter.mp hj).1,?_⟩
    intro a ha' b hb k hk h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha'
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hb
    obtain ⟨z,_,_,hz,_⟩ := mem_segment2 (hseg a h₁ b h₃ k hk h)
    refine mem_filter.mpr ⟨hc.2 _ h₁ _ h₃ k hk h,?_⟩
    change x a = x i at h₂
    change x b = x i at h₄
    simp only [h₂,h₄] at hz
    linarith only [hz]
  · intro p hp i hi had
    exact adjacent_survive hc hnd hopen had p hp rfl i hi rfl

end
end BLBC.Sweep.Layers.Paper
