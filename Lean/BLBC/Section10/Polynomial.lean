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


end
end BLBC.Sweep.Fields
