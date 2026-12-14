import BLBC.Section6.Comparison

/-!
# Ordered cuts on one subsequence of the original configurations
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset
noncomputable section

abbrev Param := ℚ × ℚ
abbrev CutFamily := ℕ → Param → Pt

def move (P : Measure Pt) (x z y : ℝ) (k : Param) :=
  cutDirection (direction P x) (direction P z) (direction P y) k.1 k.2

def Respects (A : ℕ → Finset Pt) (l : CutFamily) (P : Measure Pt) (x z y : ℝ) : Prop :=
  ∀ r, Typical P r → ∀ a b, dot (direction P r) (move P x z y a) <
    dot (direction P r) (move P x z y b) → HigherNear A (fun j => l j a) (fun j => l j b) r

def CutLimits (A : ℕ → Finset Pt) (l : CutFamily) (ε : ℕ → ℝ)
    (P : Measure Pt) (x z y : ℝ) : Prop :=
  ∀ i a b, Tendsto (fun j => changeCount (A j) (l j a) (l j b) (probe i) (ε j)) atTop
    (𝓝 (dot (vectorIntegral (derivative P) (probe i)) (move P x z y b - move P x z y a)))


end
end BLBC.Sweep
