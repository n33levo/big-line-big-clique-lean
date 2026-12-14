import BLBC.Section6.Motion
import BLBC.Section6.GraphTransfer
import BLBC.Section6.Restriction
import BLBC.Section6.Fit

/-!
# Preservation of nonprojectivity under the change of coordinates
-/
namespace BLBC.Sweep
open Matrix Finset Set Classical
noncomputable section

variable {Q : Finset Pt} {M : Mat} {d : Pt → ℝ} {f g w : Pt → Pt}

theorem projective_iff_matrix :
    IsProjectiveOn Q w ↔ ∃ B : Mat, ∀ p ∈ Q, w p = affineVelocity p (B *ᵥ hom p) := by
  constructor
  · rintro ⟨u,v,a,b,c,e,r,s,h⟩
    refine ⟨!![a,b,u; c,e,v; -r,-s,0],fun p hp => ?_⟩
    rw [h p hp]
    ext <;> simp [affineVelocity,projField,hom,mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  · rintro ⟨B,h⟩
    refine ⟨B 0 2,B 1 2,B 0 0-B 2 2,B 0 1,B 1 0,B 1 1-B 2 2,-B 2 0,-B 2 1,fun p hp => ?_⟩
    rw [h p hp]
    ext <;> simp [affineVelocity,projField,hom,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

lemma affine_eq_iff (p : Pt) (u v : V3) :
    affineVelocity p u = affineVelocity p v ↔ ∃ c : ℝ, u = v + c • hom p := by
  constructor
  · simp only [affineVelocity,Prod.mk.injEq]
    rintro ⟨h₁,h₂⟩
    refine ⟨u 2-v 2,?_⟩
    funext i
    fin_cases i <;> simp [hom] <;> linarith
  · rintro ⟨c,rfl⟩
    simp [affineVelocity,hom]
    constructor <;> ring

theorem ChartOn.reflect_projective (h : ChartOn Q M d f) (hg : LeftInvOn g f (Q : Set Pt))
    (hw : IsProjectiveOn (Q.image f) (pushMotion M d g w)) : IsProjectiveOn Q w := by
  obtain ⟨B,hB⟩ := projective_iff_matrix.mp hw
  refine projective_iff_matrix.mpr ⟨M⁻¹ * (B * M),fun p hp => ?_⟩
  have he := hB (f p) (mem_image_of_mem f hp)
  rw [pushMotion,hg hp] at he
  obtain ⟨c,hc⟩ := (affine_eq_iff _ _ _).mp he
  have hh : M *ᵥ liftVelocity (w p) = B *ᵥ (M *ᵥ hom p) + c • (M *ᵥ hom p) := by
    rw [h.lift_eq hp,hc,h.coord p hp,smul_add,mulVec_smul,smul_comm c (d p)]
  have h' := congrArg (fun u => M⁻¹ *ᵥ u) hh
  simp only [mulVec_add,mulVec_smul,mulVec_mulVec,Matrix.nonsing_inv_mul _ h.unit,one_mulVec] at h'
  rw [← affine_lift p (w p)]
  exact (affine_eq_iff _ _ _).mpr ⟨c,h'⟩

theorem ChartOn.nonrigid {L t Δ : ℕ} {D : SimpleGraph Pt} (h : ChartOn Q M d f)
    (ha : Admissible L t Δ Q D) (hw : IsMotion Q w ∧ ¬ IsProjectiveOn Q w) :
    ∃ (D' : SimpleGraph Pt) (w' : Pt → Pt), Admissible L t Δ (Q.image f) D' ∧
      IsMotion (Q.image f) w' ∧ ¬ IsProjectiveOn (Q.image f) w' := by
  have hg := h.inj.leftInvOn_invFunOn
  exact ⟨_,_,h.admissible hg ha,h.motion hg hw.1,fun he => hw.2 (h.reflect_projective hg he)⟩

end
end BLBC.Sweep
