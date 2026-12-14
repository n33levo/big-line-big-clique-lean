import BLBC.Section10.Hilbert

/-!
# The zeroth and first slope equations fix the shape of both fields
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

def Shape (S : Set ℝ) (n : ℕ) (U V : Row) (P Q R T : ℝ → ℝ) :=
  (Smooth P ∧ Smooth Q ∧ Smooth R ∧ Smooth T) ∧
  ∀ x ∈ S, ∀ y ∈ inner n,
    V x y = P y + x*Q y ∧ U x y = R y + x*T y + x^2*deriv Q y

lemma in_slopes (n : ℕ) : 0 ∈ slopes n := ⟨neg_neg_of_pos (radius_pos n),radius_pos n⟩

lemma local_deriv {A B : ℝ → ℝ} {p q : ℝ} (ha : a ∈ inner n)
    (h : ∀ y ∈ inner n, A y = B y)
    (hp : HasDerivAt A p a) (hq : HasDerivAt B q a) : p = q := by
  apply hp.unique
  apply hq.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ha] with y hy
  exact h y hy

lemma intercept_smooth {g h : ℝ → ℝ} (hg : Smooth g) (hh : Smooth h) (u v : ℝ) :
    Smooth (fun y => intercept u v (g y) (h y)) :=
  ((contDiff_const.mul hg).sub (contDiff_const.mul hh)).div_const _

lemma gradient_smooth {g h : ℝ → ℝ} (hg : Smooth g) (hh : Smooth h) (u v : ℝ) :
    Smooth (fun y => gradient u v (g y) (h y)) := (hh.sub hg).div_const _


def D (G : Row) : Row := fun x => deriv (G x)

lemma Shape.diff (h : Shape S n U V P Q R T)
    (hs : ∀ x ∈ S, Smooth (U x) ∧ Smooth (V x)) :
    Shape S n (D U) (D V) (deriv P) (deriv Q) (deriv R) (deriv T) := by
  obtain ⟨⟨hP,hQ,hR,hT⟩,he⟩ := h
  refine ⟨⟨smooth_deriv hP,smooth_deriv hQ,smooth_deriv hR,smooth_deriv hT⟩,?_⟩
  intro x hx y hy
  constructor
  · exact local_deriv (B := fun t => P t+x*Q t) hy (fun t ht => (he x hx t ht).1)
      (has_d (hs x hx).2 y) ((has_d hP y).add ((has_d hQ y).const_mul x))
  exact local_deriv (B := fun t => R t+x*T t+x^2*deriv Q t) hy (fun t ht => (he x hx t ht).2)
    (has_d (hs x hx).1 y) (((has_d hR y).add ((has_d hT y).const_mul x)).add
      ((has_d (smooth_deriv hQ) y).const_mul _))

end
end BLBC.Sweep.Fields
