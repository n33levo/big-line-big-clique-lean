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

lemma residual_le {S : Finset Pt} {p : Pt} (hp : p ∈ S) (w : Pt → Pt) (M : Mat) :
    ‖w p - asField M p‖ ≤ maxResidual S w M :=
  norm_le_pi_norm ((fun i : ↥S => w i.val) - onLabels S M) ⟨p,hp⟩

lemma residual_lt {S : Finset Pt} {w : Pt → Pt} {M : Mat} {r : ℝ} (hr : 0 < r)
    (h : ∀ p ∈ S, ‖w p - asField M p‖ < r) : maxResidual S w M < r :=
  (pi_norm_lt_iff hr).mpr (fun i => h _ i.property)

theorem minimize_fixed (S : Finset Pt) (w : Pt → Pt) :
    ∃ M, ∀ N, maxResidual S w M ≤ maxResidual S w N := by
  let V := LinearMap.range (onLabels S)
  let v := fun i : ↥S => w i.val
  obtain ⟨u,hu,he⟩ := exists_mem_closure_infDist_eq_dist
    (s := (V : Set (↥S → Pt))) ⟨0,V.zero_mem⟩ v
  rw [V.isClosed_of_finiteDimensional.closure_eq] at hu
  obtain ⟨M,rfl⟩ := hu
  refine ⟨M,fun N => ?_⟩
  have h := infDist_le_dist_of_mem (x := v) (s := (V : Set (↥S → Pt)))
    (show onLabels S N ∈ V from ⟨N,rfl⟩)
  rw [he,dist_eq_norm,dist_eq_norm] at h
  exact h

theorem minimize_quantile (P : Finset Pt) (w : Pt → Pt) {k : ℕ} (hk : k ≤ P.card) :
    ∃ S ⊆ P, S.card = k ∧ ∃ M, ∀ T ⊆ P, T.card = k → ∀ N,
      maxResidual S w M ≤ maxResidual T w N := by
  choose M hM using fun S => minimize_fixed S w
  obtain ⟨S,hs,hmin⟩ := (P.powersetCard k).exists_min_image (fun S => maxResidual S w (M S))
    (powersetCard_nonempty.mpr hk)
  exact ⟨S,(mem_powersetCard.mp hs).1,(mem_powersetCard.mp hs).2,M S,
    fun T hT ht N => (hmin _ (mem_powersetCard.mpr ⟨hT,ht⟩)).trans (hM T N)⟩

end
end BLBC.Sweep
