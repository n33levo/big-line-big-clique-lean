import BLBC.Section9.Transfer

/-!
# A minimal cross-group distance bounds the multiplicities
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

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
  intro i _ T hT he
  let G := S.filter fun j => x j = x i
  let J := S.filter fun j => x j ≠ x i
  have hj : J.Nonempty := by
    by_contra h
    apply hspan
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨(x i,0),(0,1),?_⟩
    rintro _ ⟨j,hj,rfl⟩
    have hx : x j = x i := by_contra fun h' => h ⟨j,mem_filter.mpr ⟨hj,h'⟩⟩
    exact ⟨H j,by simp [vadd_eq_add,hx]⟩
  have hG : BlockerClosed P G := by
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
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image J (fun j => |x j-x i|) hj
  obtain ⟨hp',hpi⟩ := mem_filter.mp hp
  have hT' : T ⊆ G := fun j hj => mem_filter.mpr ⟨hT hj,he j hj⟩
  refine (Finset.card_le_card hT').trans (card_lt_of_surv hB ha hG (hc.1 hp')
    (fun h => hpi (mem_filter.mp h).2) ?_).le
  intro r hr
  obtain ⟨hr',hri⟩ := mem_filter.mp hr
  have hpr : x p ≠ x r := fun e => hpi (e.trans hri)
  refine ⟨?_,hnd p hp' r hr' hpr⟩
  intro k hk h
  obtain ⟨z,hz,hz',heq,_,_⟩ := mem_openSegment3 (hopen p hp' r hr' hpr k hk h)
  have he' : x k - x i = (1-z)*(x p-x i) := by
    change x k = (1-z)*x p + z*x r at heq
    rw [heq,hri]; ring
  have hne : x k ≠ x i := sub_ne_zero.mp (he'.symm ▸
    mul_ne_zero (sub_pos.mpr hz').ne' (sub_ne_zero.mpr hpi))
  have hle := hmin k (mem_filter.mpr ⟨hc.2 _ hp' _ hr' _ hk h,hne⟩)
  rw [he',abs_mul,abs_of_pos (sub_pos.mpr hz')] at hle
  exact (mul_lt_of_lt_one_left (abs_pos.mpr (sub_ne_zero.mpr hpi))
    (sub_lt_self 1 hz)).not_ge hle

end
end BLBC.Sweep.Layers

