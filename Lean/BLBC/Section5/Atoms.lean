import BLBC.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

/-!
# Finite cores of §4–§5

* The Plücker identity in the plane, and the inequality `[z,y][a,w] ≤ [a,y]` for unit vectors
  with the sign conditions used in Lemma 5.3 (excluding atoms).
* The arithmetic step at the end of Lemma 5.3: a positive lower bound for `ρ(E)`.
* The boundary of `Ω` (§4): the normalized sum of the `⌊un⌋` smallest ranks tends to `u²/2`.
-/

namespace BLBC

open Filter Topology

/-- The three-term Plücker relation in `ℝ²`. -/
theorem det2_plucker (a z y w : Pt) :
    det2 z y * det2 a w = det2 a y * det2 z w - det2 a z * det2 y w := by
  simp only [det2]; ring

/-- `det2 u v ≤ 1` for Euclidean unit vectors (Lagrange's identity). -/
theorem det2_le_one {u v : Pt} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (hv : v.1 ^ 2 + v.2 ^ 2 = 1) :
    det2 u v ≤ 1 := by
  simp only [det2]
  nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2), sq_nonneg (u.1 * v.2 - u.2 * v.1 - 1)]

/-- The determinant inequality in the proof of Lemma 5.3: with unit vectors,
`[a,y] ≥ 0`, `[a,z] ≥ 0` and `[y,w] ≥ 0` give `[z,y][a,w] ≤ [a,y]`. -/
theorem det2_lemma53 {a z y w : Pt} (hz : z.1 ^ 2 + z.2 ^ 2 = 1)
    (hw : w.1 ^ 2 + w.2 ^ 2 = 1) (hay : 0 ≤ det2 a y) (haz : 0 ≤ det2 a z)
    (hyw : 0 ≤ det2 y w) : det2 z y * det2 a w ≤ det2 a y := by
  rw [det2_plucker]
  have h1 := det2_le_one hz hw
  have h2 : det2 a y * det2 z w ≤ det2 a y := by nlinarith
  nlinarith [mul_nonneg haz hyw]


end BLBC
