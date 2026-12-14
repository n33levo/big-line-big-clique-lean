import BLBC.Section6.Incidence

/-!
# Transporting the linearized incidence equations

A homogeneous displacement is defined up to adding a multiple of
the homogeneous position. Subtracting its last coordinate times
that position gives the affine displacement.
-/
namespace BLBC.Sweep
open Matrix Finset Set Classical
noncomputable section

def liftVelocity (w : Pt) : V3 := ![w.1,w.2,0]
def affineVelocity (p : Pt) (u : V3) : Pt := (u 0 - u 2 * p.1, u 1 - u 2 * p.2)

@[simp] lemma affine_lift (p w : Pt) : affineVelocity p (liftVelocity w) = w := by
  simp [affineVelocity,liftVelocity]

def linDet (i j k : Pt) (u v w : V3) :=
  det3 u (hom j) (hom k) + det3 (hom i) v (hom k) + det3 (hom i) (hom j) w

lemma linDet_eq {i j k : Pt} {t : ℝ} (hk : k = (1-t) • i + t • j) (u v w : V3) :
    linDet i j k u v w = det2 (j-i)
      (affineVelocity k w - (1-t) • affineVelocity i u - t • affineVelocity j v) := by
  subst k
  simp [linDet,affineVelocity,det3,det2,hom]
  ring

lemma motion_hom {Q : Finset Pt} {w : Pt → Pt} (hw : IsMotion Q w)
    {i j k : Pt} (hi : i ∈ Q) (hj : j ∈ Q) (hk : k ∈ Q) (h : k ∈ openSegment ℝ i j) :
    linDet i j k (liftVelocity (w i)) (liftVelocity (w j)) (liftVelocity (w k)) = 0 := by
  obtain ⟨t,h₀,h₁,he⟩ := mem_openSegment_iff'.mp h
  rw [linDet_eq he,affine_lift,affine_lift,affine_lift]
  exact hw _ hi _ hj _ hk t h₀ h₁ he

def pushV (M : Mat) (d : Pt → ℝ) (w : Pt → Pt) (p : Pt) : V3 :=
  (d p)⁻¹ • (M *ᵥ liftVelocity (w p))

def pushMotion (M : Mat) (d : Pt → ℝ) (g w : Pt → Pt) (p : Pt) :=
  affineVelocity p (pushV M d w (g p))

variable {Q : Finset Pt} {M : Mat} {d : Pt → ℝ} {f g w : Pt → Pt} {i j k : Pt}

lemma ChartOn.lift_eq (h : ChartOn Q M d f) (hi : i ∈ Q) (w : Pt → Pt) :
    M *ᵥ liftVelocity (w i) = d i • pushV M d w i := by
  rw [pushV,smul_inv_smul₀ (h.pos i hi).ne']

lemma ChartOn.push_det (h : ChartOn Q M d f) (hw : IsMotion Q w)
    (hi : i ∈ Q) (hj : j ∈ Q) (hk : k ∈ Q) (he : k ∈ openSegment ℝ i j) :
    linDet (f i) (f j) (f k) (pushV M d w i) (pushV M d w j) (pushV M d w k) = 0 := by
  have ht := congrArg (fun r => M.det * r) (motion_hom hw hi hj hk he)
  change M.det * linDet _ _ _ _ _ _ = M.det * 0 at ht
  unfold linDet at ht
  rw [mul_add,mul_add,mul_zero,← det3_mulVec,← det3_mulVec,← det3_mulVec,
    h.coord _ hi,h.coord _ hj,h.coord _ hk,h.lift_eq hi,h.lift_eq hj,h.lift_eq hk,
    det3_smul,det3_smul,det3_smul,← mul_add,← mul_add] at ht
  exact (mul_eq_zero.mp ht).resolve_left
    (mul_pos (mul_pos (h.pos _ hi) (h.pos _ hj)) (h.pos _ hk)).ne'

theorem ChartOn.motion (h : ChartOn Q M d f) (hg : LeftInvOn g f (Q : Set Pt))
    (hw : IsMotion Q w) : IsMotion (Q.image f) (pushMotion M d g w) := by
  intro i hi j hj k hk t h₀ h₁ he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hk
  have hs := (h.segment ha hb hc).mp (mem_openSegment_iff'.mpr ⟨t,h₀,h₁,he⟩)
  simp only [pushMotion,hg ha,hg hb,hg hc]
  rw [← linDet_eq he]
  exact h.push_det hw ha hb hc hs

end
end BLBC.Sweep
