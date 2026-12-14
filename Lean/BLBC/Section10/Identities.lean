import BLBC.Section10.Polynomial

/-!
# The third equation and the scalar differential identities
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

def Identities (n : ℕ) (P Q R T : ℝ → ℝ) :=
  ∀ y ∈ inner n, deriv (deriv P) y = 2*deriv T y ∧ deriv (deriv Q) y = 0 ∧
    deriv (deriv R) y = 0 ∧ deriv (deriv T) y = 0 ∧ deriv (deriv (deriv P)) y = 0

lemma same_smooth (h : Respects S n U V) (k : ℕ) :
    ∀ x ∈ S, Smooth ((D^[k] U) x) ∧ Smooth ((D^[k] V) x) := by
  induction k with
  | zero => exact h.1
  | succ k ih =>
    intro x hx
    simp only [Function.iterate_succ_apply']
    exact ⟨smooth_deriv (ih x hx).1,smooth_deriv (ih x hx).2⟩

theorem coefficient_identities (hr : Respects S n U V) (hs : S.Infinite)
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) (h : Shape S n U V P Q R T) :
    Identities n P Q R T := by
  have hh {z : ℝ} (hz : z ∈ inner n) := second_coefficients hr hs hu hv hne h hz
  have h₁ := h.diff hr.1
  have h₂ := h₁.diff (same_smooth hr 1)
  have h₃ := h₂.diff (same_smooth hr 2)
  intro y hy
  have hP := local_deriv (A := deriv (deriv P)) (B := fun z => 2 * deriv T z)
    hy (fun _ h' => (hh h').1) (has_d h₂.1.1 y)
    ((has_d h₁.1.2.2.2 y).const_mul 2)
  have hQ := local_deriv (A := deriv (deriv Q)) (B := fun _ => (0:ℝ))
    hy (fun _ h' => (hh h').2) (has_d h₂.1.2.1 y) (hasDerivAt_const y 0)
  obtain ⟨c,d,he⟩ := (hr.jets hy).2.2.2.at_zero hu hv hne
  have hc : -3*deriv (deriv R) y = 0 ∧
      deriv (deriv (deriv P)) y - 3*deriv (deriv T) y = 0 := by
    apply cubic hs (c := c) (d := d)
    intro x hx
    have ht := he x hx
    simp only [J3,zero_mul,add_zero,sub_zero] at ht
    have hv' := (h₃.2 x hx y hy).1
    have hu' := (h₂.2 x hx y hy).2
    unfold D at hv' hu'
    rw [hv',hu',hQ] at ht
    linarith
  exact ⟨(hh hy).1,(hh hy).2,by linarith [hc.1],by linarith [hc.2],by linarith [hc.2]⟩

end
end BLBC.Sweep.Fields

