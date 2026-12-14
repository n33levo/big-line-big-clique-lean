import BLBC.Section10.Shape

/-!
# Detecting coefficients of low-degree polynomials on typical abscissas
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

lemma typical_infinite [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (h : ∀ᵐ x ∂ξ, x ∈ S) : S.Infinite := by
  intro hf
  obtain ⟨_,hx,hx'⟩ := (h.and (hf.countable.ae_notMem ξ)).exists
  exact hx' hx

open Polynomial in
lemma cubic (hs : S.Infinite) {a b c d : ℝ}
    (h : ∀ x ∈ S, a*x^2+b*x^3 = c+x*d) : a = 0 ∧ b = 0 := by
  let p : Polynomial ℝ := C a * Polynomial.X^2 + C b * Polynomial.X^3
  let q : Polynomial ℝ := C c + Polynomial.X * C d
  have hp : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hs.mono
    intro x hx
    change eval x p = eval x q
    simpa [p,q,mul_comm x d] using h x hx
  have he (x : ℝ) : a*x^2+b*x^3 = c+x*d := by
    simpa [p,q,mul_comm x d] using congrArg (eval x) hp
  constructor <;> linarith [he 0,he 1,he (-1),he 2]

lemma LinearRows.at_zero (h : LinearRows S n G) (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    ∃ c d, ∀ x ∈ S, G x 0 = c+x*d :=
  ⟨_,_,fun x hx => interpolate hne (h u hu v hv x hx 0 (in_slopes n))⟩

lemma second_coefficients (hr : Respects S n U V) (hs : S.Infinite)
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) (h : Shape S n U V P Q R T)
    (hy : y ∈ inner n) :
    deriv (deriv P) y = 2 * deriv T y ∧ deriv (deriv Q) y = 0 := by
  have h₁ := h.diff hr.1
  have h₂ := h₁.diff (fun x hx =>
    ⟨smooth_deriv (hr.1 x hx).1,smooth_deriv (hr.1 x hx).2⟩)
  obtain ⟨c,d,he⟩ := (hr.jets hy).2.2.1.at_zero hu hv hne
  have hc : deriv (deriv P) y - 2 * deriv T y = 0 ∧ -deriv (deriv Q) y = 0 := by
    apply cubic hs (c := c) (d := d + 2 * deriv R y)
    intro x hx
    have hh := he x hx
    simp only [J2,zero_mul,add_zero,sub_zero] at hh
    have hv' := (h₂.2 x hx y hy).1
    have hu' := (h₁.2 x hx y hy).2
    unfold D at hv' hu'
    rw [hv',hu'] at hh
    linarith
  exact ⟨sub_eq_zero.mp hc.1,neg_eq_zero.mp hc.2⟩

end
end BLBC.Sweep.Fields

