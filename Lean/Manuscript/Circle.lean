import BLBC.Geometry
import Mathlib.Tactic.Ring

/-! Page 1. A point common to any finite family of diameters blocks
each opposite pair until that point is removed. -/
namespace BLBC.Manuscript
open Classical

def radiusSq (c x : Pt) := (x.1 - c.1)^2 + (x.2 - c.2)^2

theorem diameter {P : Finset Pt} {c : Pt} {r : ℝ} (hr : 0 < r)
    (hs : ∀ x ∈ P, radiusSq c x = r)
    {x y : Pt} (hx : x ∈ P) (hy : y ∈ P) (hc : x + y = c + c) :
    x ≠ y ∧ ¬ Visible (insert c P) x y ∧ Visible P x y := by
  have hx' := hs x hx
  have h₁ : y.1 = 2*c.1 - x.1 := by
    have h := congrArg Prod.fst hc
    simp only [Prod.fst_add] at h
    linarith
  have h₂ : y.2 = 2*c.2 - x.2 := by
    have h := congrArg Prod.snd hc
    simp only [Prod.snd_add] at h
    linarith
  have ho : c ∈ openSegment ℝ x y := by
    refine mem_openSegment_iff'.mpr ⟨1/2,by norm_num,by norm_num,?_⟩
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,h₁,h₂] <;> ring
  have hv : Visible P x y := by
    intro z hz hi
    obtain ⟨θ,hθ,hθ',rfl⟩ := mem_openSegment_iff'.mp hi
    have h := hs _ hz
    have h' : radiusSq c ((1-θ) • x + θ • y) = (1-2*θ)^2 * r := by
      rw [← hx']
      simp only [radiusSq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul,h₁,h₂]
      ring
    rw [h] at h'
    have hp : 0 < θ*(1-θ)*r := mul_pos (mul_pos hθ (sub_pos.mpr hθ')) hr
    linarith
  refine ⟨?_,fun h => h c (Finset.mem_insert_self _ _) ho,hv⟩
  intro he
  apply hv y hy
  rw [he]
  exact (left_mem_openSegment_iff).mpr rfl

end BLBC.Manuscript
