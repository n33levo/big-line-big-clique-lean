import BLBC.Section8.Lemma83
import BLBC.Section9

/-!
# Every change of membership crosses a tile using that label
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

variable {P : Finset Pt} {k x y : Pt} {c d : Pt → ℝ}

lemma polygon_convex (P : Finset Pt) : Convex ℝ (polygon P) := by
  rintro _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩ a b ha hb hab
  refine ⟨fun i => a*c i + b*d i,fun i hi => ?_,?_⟩
  · exact ⟨add_nonneg (mul_nonneg ha (hc _ hi).1) (mul_nonneg hb (hd _ hi).1),
      (add_le_add (mul_le_of_le_one_right ha (hc _ hi).2)
        (mul_le_of_le_one_right hb (hd _ hi).2)).trans hab.le⟩
  ext <;> simp only [point,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum] <;> ring

def color (P : Finset Pt) (k : Pt) (p : Index) : ℝ :=
  if score P (event P p) k < score P (event P p) p.1 then 1 else 0

def patch (P : Finset Pt) (k : Pt) (b : ℝ) : Set Pt :=
  ⋃ p ∈ (pairs P).filter (fun p => k ≠ p.1 ∧ k ≠ p.2 ∧ color P k p = b), Second.cell P p.1 p.2

lemma patch_closed (P : Finset Pt) (k : Pt) (b : ℝ) : IsClosed (patch P k b) :=
  isClosed_biUnion_finset fun _ hp => (Second.cell_compact (mem_filter.mp hp).1).isClosed

lemma patch_eq (hx : InjOn Prod.fst (P : Set Pt)) (hk : k ∈ P)
    (hc : Second.represents P x c) {b : ℝ} (h : x ∈ patch P k b) : c k = b := by
  obtain ⟨p,hp,d,hd,he⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp hp
  exact (Second.represents.unique hx hc ⟨⟨_,_,hd⟩,he⟩ hk).trans ((hd.fixed hk h₁ h₂).trans h₃)

theorem crossing (hx : InjOn Prod.fst (P : Set Pt)) (hn : 2 ≤ P.card)
    (hk : k ∈ P) (hc : Second.represents P x c) (hd : Second.represents P y d) (hne : c k ≠ d k) :
    ∃ p ∈ pairs P, (k = p.1 ∨ k = p.2) ∧ (segment ℝ x y ∩ Second.cell P p.1 p.2).Nonempty := by
  by_contra h
  have hm {z : Pt} {u : Pt → ℝ} (hu : Second.represents P z u) : z ∈ polygon P :=
    ⟨u,hu.1.choose_spec.choose_spec.2.1,hu.2⟩
  have hcov : segment ℝ x y ⊆ patch P k (c k) ∪ patch P k (d k) := by
    intro z hz
    have hp := (polygon_convex P).segment_subset (hm hc) (hm hd) hz
    obtain ⟨a,b,hab⟩ := (Second.tiling hx hn z).mp hp
    have hpair : (a,b) ∈ pairs P := hab.choose_spec.1.1
    have hno : ¬(k = a ∨ k = b) := fun e => h ⟨(a,b),hpair,e,z,hz,hab⟩
    have hcol : z ∈ patch P k (color P k (a,b)) :=
      Set.mem_iUnion₂.mpr ⟨(a,b),mem_filter.mpr
        ⟨hpair,(not_or.mp hno).1,(not_or.mp hno).2,rfl⟩,hab⟩
    have hb : ∀ {w : Pt} {u : Pt → ℝ}, w ∈ segment ℝ x y → Second.represents P w u →
        u k = 0 ∨ u k = 1 := by
      rintro w u hw ⟨⟨i,j,hu⟩,he⟩
      have he' : ¬(k = i ∨ k = j) := fun e => h ⟨(i,j),hu.1,e,w,hw,u,hu,he⟩
      rw [hu.fixed hk (not_or.mp he').1 (not_or.mp he').2]
      split <;> simp
    have hcd : color P k (a,b) = c k ∨ color P k (a,b) = d k := by
      unfold color
      rcases hb (left_mem_segment ℝ x y) hc with h₁|h₁ <;>
        rcases hb (right_mem_segment ℝ x y) hd with h₂|h₂ <;>
          split <;> grind
    rcases hcd with e|e
    · exact Or.inl (e ▸ hcol)
    · exact Or.inr (e ▸ hcol)
  have h₁ := left_mem_segment ℝ x y
  have h₂ := right_mem_segment ℝ x y
  have hp : x ∈ patch P k (c k) := (hcov h₁).resolve_right fun e => hne (patch_eq hx hk hc e)
  have hq : y ∈ patch P k (d k) := (hcov h₂).resolve_left fun e => hne (patch_eq hx hk hd e).symm
  obtain ⟨z,hz,hz₁,hz₂⟩ := isPreconnected_closed_iff.mp (convex_segment (𝕜 := ℝ) x y).isPreconnected
    _ _ (patch_closed _ _ _) (patch_closed _ _ _) hcov ⟨x,h₁,hp⟩ ⟨y,h₂,hq⟩
  obtain ⟨i,j,u,hu,he⟩ := (Second.tiling hx hn z).mp
    ((polygon_convex P).segment_subset (hm hc) (hm hd) hz)
  have hr : Second.represents P z u := ⟨⟨i,j,hu⟩,he⟩
  exact hne ((patch_eq hx hk hr hz₁).symm.trans (patch_eq hx hk hr hz₂))

end
end BLBC.Sweep.Layers

