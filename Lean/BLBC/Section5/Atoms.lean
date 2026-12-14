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

/-- The arithmetic conclusion of Lemma 5.3. `c ≤ (L/κ) ρE` after dividing by `λ(E) > 0`, where
`c = B₀⁻¹ ρ{a}` and `κ = [a,w] > 0`. Hence `ρ(E) ≥ c κ / L`, a fixed positive bound. -/
theorem lemma53_arith {c κ L ρE lam : ℝ} (hκ : 0 < κ) (hL : 0 < L) (hlam : 0 < lam)
    (h : c * lam ≤ L / κ * ρE * lam) : c * κ / L ≤ ρE := by
  have h' : c ≤ L / κ * ρE := le_of_mul_le_mul_right h hlam
  rw [div_le_iff₀ hL]
  have : L / κ * ρE * κ = L * ρE := by field_simp
  calc c * κ ≤ L / κ * ρE * κ := mul_le_mul_of_nonneg_right h' hκ.le
    _ = ρE * L := by rw [this]; ring

/-- `∑_{i ≤ m} i = m(m+1)/2` (over `ℝ`). -/
lemma sum_range_id_real (m : ℕ) : ∑ i ∈ Finset.range (m + 1), (i : ℝ) = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **The boundary of `Ω` (§4).** With ranks `r_i = i/n`, the first `⌊un⌋` steps
`e_i = (1, r_i)/n` reach height `n⁻¹ ∑_{i ≤ ⌊un⌋} i/n → u²/2`. This is the lower boundary
`v = u²/2`. The upper boundary `v = u - u²/2` is the complementary sum. -/
theorem tendsto_lower_boundary (u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range (⌊u * n⌋₊ + 1), (i : ℝ) / n) / n) atTop
      (𝓝 (u ^ 2 / 2)) := by
  -- the sum equals `m(m+1)/(2n²)` with `m = ⌊un⌋`
  have key : ∀ n : ℕ, 0 < n →
      (∑ i ∈ Finset.range (⌊u * n⌋₊ + 1), (i : ℝ) / n) / n =
        ((⌊u * n⌋₊ : ℝ) / n) * (((⌊u * n⌋₊ : ℝ) + 1) / n) / 2 := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [← Finset.sum_div, sum_range_id_real]
    field_simp
  -- `⌊un⌋/n → u`
  have hfl : Tendsto (fun n : ℕ => (⌊u * n⌋₊ : ℝ) / n) atTop (𝓝 u) := by
    have h1 : Tendsto (fun n : ℕ => (⌊u * n⌋₊ : ℝ) / n) atTop (𝓝 u) := by
      have := (tendsto_nat_floor_mul_div_atTop (a := u) hu).comp tendsto_natCast_atTop_atTop
      exact this
    exact h1
  have hfl1 : Tendsto (fun n : ℕ => ((⌊u * n⌋₊ : ℝ) + 1) / n) atTop (𝓝 u) := by
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have := hfl.add h2
    simp only [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [add_div]
  have hlim := (hfl.mul hfl1).div_const 2
  have e : u * u / 2 = u ^ 2 / 2 := by ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (key n hn).symm

end BLBC
