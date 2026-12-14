import BLBC.Section10.Relation

/-!
# Three slope derivatives of the smoothed line equations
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

abbrev Smooth (g : ℝ → ℝ) := ContDiff ℝ ∞ g

lemma smooth_deriv {g : ℝ → ℝ} (h : Smooth g) : Smooth (deriv g) :=
  (contDiff_infty_iff_deriv.mp h).2

lemma has_d {g : ℝ → ℝ} (h : Smooth g) (a : ℝ) : HasDerivAt g (deriv g a) a :=
  ((contDiff_infty_iff_deriv.mp h).1 a).hasDerivAt

lemma along_d {g : ℝ → ℝ} (h : Smooth g) (x a c : ℝ) :
    HasDerivAt (fun t => g (a+t*x)) (deriv g (a+c*x)*x) c := by
  have hh : HasDerivAt (fun t => a+t*x) x c := by
    simpa using ((hasDerivAt_id' c).mul_const x).const_add a
  exact (has_d h (a+c*x)).comp c hh

def J0 (U V : Row) (a : ℝ) : Row := fun x c => V x (a+c*x)-c*U x (a+c*x)
def J1 (U V : Row) (a : ℝ) : Row := fun x c =>
  x * deriv (V x) (a+c*x) - U x (a+c*x) - c*(x * deriv (U x) (a+c*x))
def J2 (U V : Row) (a : ℝ) : Row := fun x c =>
  x^2 * deriv (deriv (V x)) (a+c*x) - 2*x * deriv (U x) (a+c*x) -
    c*(x^2 * deriv (deriv (U x)) (a+c*x))
def J3 (U V : Row) (a : ℝ) : Row := fun x c =>
  x^3 * deriv (deriv (deriv (V x))) (a+c*x) - 3*x^2 * deriv (deriv (U x)) (a+c*x) -
    c*(x^3 * deriv (deriv (deriv (U x))) (a+c*x))

lemma first_d (hu : Smooth (U x)) (hv : Smooth (V x)) (a c : ℝ) :
    HasDerivAt (J0 U V a x) (J1 U V a x c) c := by
  unfold J0 J1
  convert (along_d hv x a c).sub ((hasDerivAt_id' c).mul (along_d hu x a c)) using 1
  ring

lemma second_d (hu : Smooth (U x)) (hv : Smooth (V x)) (a c : ℝ) :
    HasDerivAt (J1 U V a x) (J2 U V a x c) c := by
  unfold J1 J2
  convert (((along_d (smooth_deriv hv) x a c).const_mul x).sub (along_d hu x a c)).sub
    ((hasDerivAt_id' c).mul ((along_d (smooth_deriv hu) x a c).const_mul x)) using 1
  ring

lemma third_d (hu : Smooth (U x)) (hv : Smooth (V x)) (a c : ℝ) :
    HasDerivAt (J2 U V a x) (J3 U V a x c) c := by
  unfold J2 J3
  convert (((along_d (smooth_deriv (smooth_deriv hv)) x a c).const_mul (x^2)).sub
    ((along_d (smooth_deriv hu) x a c).const_mul (2*x))).sub
    ((hasDerivAt_id' c).mul ((along_d (smooth_deriv (smooth_deriv hu)) x a c).const_mul
      (x^2))) using 1
  ring

def RowDeriv (S : Set ℝ) (G H : Row) :=
  ∀ x ∈ S, ∀ c, HasDerivAt (G x) (H x c) c

def LinearRows (S : Set ℝ) (n : ℕ) (G : Row) :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ x ∈ S, ∀ c ∈ slopes n, Balance u v x G c

lemma LinearRows.diff (h : LinearRows S n G) (hd : RowDeriv S G H) :
    LinearRows S n H := by
  intro u hu v hv x hx c hc
  have h₁ := (hd x hx c).const_mul (v-u)
  have h₂ := ((hd u hu c).const_mul (v-x)).add ((hd v hv c).const_mul (x-u))
  apply h₁.unique
  apply h₂.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hc] with t ht
  exact h u hu v hv x hx t ht

theorem Respects.jets (h : Respects S n U V) (ha : a ∈ inner n) :
    LinearRows S n (J0 U V a) ∧ LinearRows S n (J1 U V a) ∧
    LinearRows S n (J2 U V a) ∧ LinearRows S n (J3 U V a) := by
  have h₀ : LinearRows S n (J0 U V a) :=
    fun u hu v hv x hx => h.2 u hu v hv x hx a ha
  have h₁ := h₀.diff (H := J1 U V a) (fun x hx => first_d (h.1 x hx).1 (h.1 x hx).2 _)
  have h₂ := h₁.diff (H := J2 U V a) (fun x hx => second_d (h.1 x hx).1 (h.1 x hx).2 _)
  exact ⟨h₀,h₁,h₂,h₂.diff (fun x hx => third_d (h.1 x hx).1 (h.1 x hx).2 _)⟩

end
end BLBC.Sweep.Fields

