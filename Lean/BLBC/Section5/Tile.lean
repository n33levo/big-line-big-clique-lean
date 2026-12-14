import BLBC.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weighted prefixes on a tile (Section 5, step 14: algebraic core)

On the tile `T_ij` with ranks `x = r_i < y = r_j`, the affine interpolant of the weighted prefix
function `F_{n,f}` has gradient `(a, b)` determined by `a + x b = f(x)`, `a + y b = f(y)`
(equation (5.2) of the manuscript), and the determinant of two such gradients is
`(f(x) g(y) - f(y) g(x)) / (y - x)`.
-/

namespace BLBC

/-- The tile gradient (5.2). -/
noncomputable def tileGrad (x y fx fy : ℝ) : Pt :=
  ((y * fx - x * fy) / (y - x), (fy - fx) / (y - x))

theorem tileGrad_spec {x y fx fy : ℝ} (hxy : x < y) :
    (tileGrad x y fx fy).1 + x * (tileGrad x y fx fy).2 = fx ∧
      (tileGrad x y fx fy).1 + y * (tileGrad x y fx fy).2 = fy := by
  have h : y - x ≠ 0 := sub_ne_zero.2 hxy.ne'
  simp only [tileGrad]
  constructor <;> field_simp <;> ring

/-- (5.2) is the unique solution. -/
theorem tileGrad_unique {x y fx fy a b : ℝ} (hxy : x < y) (h1 : a + x * b = fx)
    (h2 : a + y * b = fy) : (a, b) = tileGrad x y fx fy := by
  have h : y - x ≠ 0 := sub_ne_zero.2 hxy.ne'
  simp only [tileGrad, Prod.mk.injEq]
  constructor <;> field_simp <;> [linear_combination (-x) * h2 + y * h1; linear_combination h2 - h1]

/-- The determinant of two tile gradients. -/
theorem det2_tileGrad {x y fx fy gx gy : ℝ} (hxy : x < y) :
    det2 (tileGrad x y fx fy) (tileGrad x y gx gy) = (fx * gy - fy * gx) / (y - x) := by
  have h : y - x ≠ 0 := sub_ne_zero.2 hxy.ne'
  simp only [det2, tileGrad]
  field_simp
  ring

/-- Gradient bounds: `|b| ≤ Lip f` and `|a| ≤ ‖f‖ + Lip f` on `[0,1]`. -/
theorem tileGrad_bound {x y fx fy K C : ℝ} (hxy : x < y) (hx : 0 ≤ x) (hy1 : y ≤ 1)
    (hLip : |fy - fx| ≤ K * (y - x)) (hC : |fx| ≤ C) :
    |(tileGrad x y fx fy).2| ≤ K ∧ |(tileGrad x y fx fy).1| ≤ C + K := by
  have hpos : 0 < y - x := sub_pos.2 hxy
  have hb : |(tileGrad x y fx fy).2| ≤ K := by
    simp only [tileGrad, abs_div, abs_of_pos hpos]
    rwa [div_le_iff₀ hpos]
  refine ⟨hb, ?_⟩
  have ha : (tileGrad x y fx fy).1 = fx - x * (tileGrad x y fx fy).2 := by
    linarith [(tileGrad_spec (fx := fx) (fy := fy) hxy).1]
  rw [ha]
  calc |fx - x * (tileGrad x y fx fy).2| ≤ |fx| + |x| * |(tileGrad x y fx fy).2| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ C + 1 * K := by
        gcongr
        rw [abs_of_nonneg hx]; linarith
    _ = C + K := by ring

end BLBC
