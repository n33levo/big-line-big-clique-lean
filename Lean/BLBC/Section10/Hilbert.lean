import BLBC.Section10.Jets

/-!
# Differentiating the two-coordinate representation in L² of the abscissas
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

abbrev Hilbert (ξ : Measure ℝ) := Lp ℝ 2 ξ

variable {A B : Hilbert ξ}

def curve (A B : Hilbert ξ) (u v : ℝ) (G : Row) (c : ℝ) : Hilbert ξ :=
  intercept u v (G u c) (G v c) • A + gradient u v (G u c) (G v c) • B


def Represents (ξ : Measure ℝ) (n : ℕ) (F : ℝ → Hilbert ξ) (G : Row) :=
  ∀ c ∈ slopes n, ∀ᵐ x ∂ξ, F c x = G x c


def InL2 (ξ : Measure ℝ) (n : ℕ) (U V : Row) (a : ℝ) :=
  ∃ F₀ F₁ F₂ F₃ : ℝ → Hilbert ξ,
    Represents ξ n F₀ (J0 U V a) ∧ Represents ξ n F₁ (J1 U V a) ∧
    Represents ξ n F₂ (J2 U V a) ∧ Represents ξ n F₃ (J3 U V a) ∧
    ∀ c ∈ slopes n, HasDerivAt F₀ (F₁ c) c ∧ HasDerivAt F₁ (F₂ c) c ∧
      HasDerivAt F₂ (F₃ c) c


end
end BLBC.Sweep.Fields
