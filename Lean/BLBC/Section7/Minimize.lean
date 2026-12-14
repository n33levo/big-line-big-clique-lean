import BLBC.Section6.Nonrigid
import BLBC.Section7
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Minimization of a velocity quantile modulo projective fields
-/
namespace BLBC.Sweep
open Matrix Finset Metric Classical
noncomputable section

def asField : Mat →ₗ[ℝ] (Pt → Pt) where
  toFun M p := affineVelocity p (M *ᵥ hom p)
  map_add' M N := by
    funext p
    ext <;> simp [affineVelocity,add_mulVec] <;> ring
  map_smul' r M := by
    funext p
    ext <;> simp [affineVelocity,smul_mulVec] <;> ring

lemma field_projective (Q : Finset Pt) (M : Mat) : IsProjectiveOn Q (asField M) :=
  projective_iff_matrix.mpr ⟨M,fun _ _ => rfl⟩

lemma field_motion (Q : Finset Pt) (M : Mat) : IsMotion Q (asField M) := by
  obtain ⟨a,b,c,d,e,f,g,h,hp⟩ := field_projective Q M
  intro i hi j hj s hs t ht ht' he
  rw [hp i hi,hp j hj,hp s hs]
  exact isMotion_projField Q a b c d e f g h i hi j hj s hs t ht ht' he

def onLabels (S : Finset Pt) : Mat →ₗ[ℝ] (↥S → Pt) where
  toFun M i := asField M i.val
  map_add' M N := by funext i; simp
  map_smul' r M := by funext i; simp

def maxResidual (S : Finset Pt) (w : Pt → Pt) (M : Mat) :=
  ‖(fun i : ↥S => w i.val) - onLabels S M‖


end
end BLBC.Sweep
