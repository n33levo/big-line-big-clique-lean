import BLBC.Section9.Transfer

/-!
# Adjacent abscissa groups in §12
-/
namespace BLBC.Sweep.Layers.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

/-- No intervening abscissa in S. The labels in either group can repeat. -/
def Adjacent (S : Finset Pt) (x : Pt → ℝ) (u v : ℝ) : Prop :=
  u ≠ v ∧ ∀ k ∈ S, ¬ ((u < x k ∧ x k < v) ∨ (v < x k ∧ x k < u))

theorem adjacent_survive {P S : Finset Pt} {D : SimpleGraph Pt} {x H V : Pt → ℝ}
    (hc : BlockerClosed P S)
    (hnd : ∀ i ∈ S, ∀ j ∈ S, x i ≠ x j → ¬ D.Adj i j)
    (hopen : ∀ i ∈ S, ∀ j ∈ S, x i ≠ x j → ∀ k ∈ P, k ∈ openSegment ℝ i j →
      ((x k,H k,V k) : Pt3) ∈ openSegment ℝ ((x i,H i,V i) : Pt3) (x j,H j,V j))
    {u v : ℝ} (had : Adjacent S x u v)
    (i : Pt) (hi : i ∈ S) (ei : x i = u) (j : Pt) (hj : j ∈ S) (ej : x j = v) :
    Visible P i j ∧ ¬ D.Adj i j := by
  subst u v
  refine ⟨?_, hnd i hi j hj had.1⟩
  intro k hk h
  obtain ⟨z,hz,hz',heq,_,_⟩ := mem_openSegment3 (hopen i hi j hj had.1 k hk h)
  change x k = (1-z)*x i + z*x j at heq
  apply had.2 k (hc.2 i hi j hj k hk h)
  rcases lt_or_gt_of_ne had.1 with hl | hl
  · left
    constructor <;> nlinarith
  · right
    constructor <;> nlinarith

theorem adjacent_exists {S : Finset Pt} {x : Pt → ℝ} {u : ℝ}
    (hj : (S.filter fun j => x j ≠ u).Nonempty) :
    ∃ p ∈ S, Adjacent S x (x p) u := by
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image _ (fun j => |x j-u|) hj
  obtain ⟨hp',hpi⟩ := mem_filter.mp hp
  refine ⟨p,hp',hpi,?_⟩
  intro k hk h
  have hle := hmin k (mem_filter.mpr ⟨hk, by rcases h with h | h <;> exact (by dsimp; linarith)⟩)
  exact (abs_lt.mpr (by
    have h₁ := le_abs_self (x p-u)
    have h₂ := neg_le_abs (x p-u)
    rcases h with h | h <;> constructor <;> linarith)).not_ge hle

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
  obtain ⟨p,hp',ha'⟩ := adjacent_exists (S := S) (x := x) (u := x i) hj
  have hpi := ha'.1
  have hT' : T ⊆ G := fun j hj => mem_filter.mpr ⟨hT hj,he j hj⟩
  refine (Finset.card_le_card hT').trans (card_lt_of_surv hB ha hG (hc.1 hp')
    (fun h => hpi (mem_filter.mp h).2) ?_).le
  intro r hr
  obtain ⟨hr',hri⟩ := mem_filter.mp hr
  exact adjacent_survive hc hnd hopen ha' p hp' rfl r hr' hri

end
end BLBC.Sweep.Layers.Manuscript


