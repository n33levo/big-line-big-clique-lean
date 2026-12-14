import BLBC.Section10.Identities

/-!
# Integrating the scalar identities on a connected height interval
-/
namespace BLBC.Sweep.Fields
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Layers Second ProbabilityTheory

open scoped ContDiff
variable {ξ : Measure ℝ} {S : Set ℝ} {U V G H : Row}
  {x u v a c y : ℝ} {n : ℕ}
variable {P Q R T : ℝ → ℝ}

lemma constant_derivative (h : Smooth P) (d : ℝ) (hd : ∀ y ∈ inner n, deriv P y = d) :
    ∃ a, ∀ y ∈ inner n, P y = a+d*y := by
  let g := fun y : ℝ => d*y
  have hg (y : ℝ) : HasDerivAt g d y := by
    simpa [g] using (hasDerivAt_id' y).const_mul d
  obtain ⟨a,ha⟩ := (show IsOpen (inner n) from isOpen_Ioo).exists_eq_add_of_deriv_eq
    isPreconnected_Ioo (contDiff_infty_iff_deriv.mp h).1.differentiableOn
    (g := g) (fun y _ => (hg y).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd _ hy).trans (hg y).deriv.symm)
  exact ⟨a,fun y hy => (ha hy).trans (add_comm _ _)⟩

lemma affine_height (h : Smooth P) (hz : ∀ y ∈ inner n, deriv (deriv P) y = 0) :
    ∃ a b, ∀ y ∈ inner n, P y = a+b*y ∧ deriv P y = b := by
  obtain ⟨b,hb⟩ := constant_derivative (smooth_deriv h) 0 hz
  simp only [zero_mul,add_zero] at hb
  obtain ⟨a,ha⟩ := constant_derivative h b hb
  exact ⟨a,b,fun y hy => ⟨ha y hy,hb y hy⟩⟩

lemma quadratic_height (h : Smooth P) (d : ℝ) (hd : ∀ y ∈ inner n, deriv (deriv P) y = 2*d) :
    ∃ a b, ∀ y ∈ inner n, P y = a+b*y+d*y^2 := by
  obtain ⟨b,hb⟩ := constant_derivative (smooth_deriv h) (2*d) hd
  let g := fun y : ℝ => b*y+d*y^2
  have hg (y : ℝ) : HasDerivAt g (b+2*d*y) y := by
    convert ((hasDerivAt_id' y).const_mul b).add (((hasDerivAt_id' y).pow 2).const_mul d) using 1
    ring
  obtain ⟨a,ha⟩ := (show IsOpen (inner n) from isOpen_Ioo).exists_eq_add_of_deriv_eq
    isPreconnected_Ioo (contDiff_infty_iff_deriv.mp h).1.differentiableOn
    (g := g) (fun y _ => (hg y).differentiableAt.differentiableWithinAt)
    (fun y hy => (hb _ hy).trans (hg y).deriv.symm)
  refine ⟨a,b,fun y hy => ?_⟩
  rw [ha hy]
  unfold g
  ring

open Matrix in
lemma matrix_field (d₁ d₂ a₁₁ a₁₂ a₂₁ a₂₂ e₁ e₂ : ℝ) (p : Pt) :
    asField !![a₁₁,a₁₂,d₁; a₂₁,a₂₂,d₂; -e₁,-e₂,0] p =
      projField d₁ d₂ a₁₁ a₁₂ a₂₁ a₂₂ e₁ e₂ p := by
  change affineVelocity p (_ *ᵥ hom p) = _
  ext <;> simp [affineVelocity,projField,hom,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem projective_on_inner (h : Shape S n U V P Q R T) (hi : Identities n P Q R T) :
    ∃ M, ∀ x ∈ S, ∀ y ∈ inner n, (U x y,V x y) = asField M (x,y) := by
  obtain ⟨q₀,q₁,hq⟩ := affine_height h.1.2.1 (fun y hy => (hi y hy).2.1)
  obtain ⟨r₀,r₁,hr⟩ := affine_height h.1.2.2.1 (fun y hy => (hi y hy).2.2.1)
  obtain ⟨s₀,p₂,hs⟩ := affine_height h.1.2.2.2 (fun y hy => (hi y hy).2.2.2.1)
  obtain ⟨p₀,p₁,hp⟩ := quadratic_height h.1.1 p₂ (n := n)
    (fun y hy => by rw [(hi y hy).1,(hs y hy).2])
  refine ⟨!![s₀,r₁,r₀; q₀,p₁,p₀; -q₁,-p₂,0],?_⟩
  intro x hx y hy
  rw [matrix_field,(h.2 x hx y hy).1,(h.2 x hx y hy).2,hp y hy,(hr y hy).1,(hs y hy).1,
    (hq y hy).1,(hq y hy).2]
  ext <;> simp only [projField] <;> ring

end
end BLBC.Sweep.Fields

