import BLBC.Section5.Tests

/-! Section 6.1. A rational piecewise linear test is specified by its value
at zero and its rational changes of slope. The initial slope is a change
at zero. The value outside the unit interval is extended constantly.
A list allows repeated or redundant knots. -/
namespace BLBC.Sweep.RationalPL
open MeasureTheory BoundedContinuousFunction
open scoped NNReal
noncomputable section
set_option maxHeartbeats 750000

abbrev Code := ℚ × List (ℚ × ℚ)

def hinge (q : ℚ) : ℝ →ᵇ ℝ := (clip - const ℝ (q:ℝ)) ⊔ 0

lemma hinge_eval {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (q : ℚ) :
    hinge q x = max (x-q) 0 := by
  change max (clip x-q) 0 = _
  rw [clip_eq hx]

lemma hinge_lip (q : ℚ) : LipschitzWith 1 (hinge q) := by
  have h : LipschitzWith 1 (fun x => clip x - (q:ℝ)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_sub_right]
    exact clip_lip.dist_le_mul x y
  exact h.max_const 0

def pieces (l : List (ℚ × ℚ)) : ℝ →ᵇ ℝ :=
  l.foldr (fun p f => (p.2:ℝ) • hinge p.1 + f) 0

def total (l : List (ℚ × ℚ)) : ℝ≥0 :=
  l.foldr (fun p k => ‖(p.2:ℝ)‖₊ + k) 0

def test (s : Code) : ℝ →ᵇ ℝ := const ℝ (s.1:ℝ) + pieces s.2

lemma pieces_lip (l : List (ℚ × ℚ)) : LipschitzWith (total l) (pieces l) := by
  induction l with
  | nil => exact LipschitzWith.const (0:ℝ)
  | cons a l ih =>
    obtain ⟨q,d⟩ := a
    have h : LipschitzWith ‖(d:ℝ)‖₊ (fun x => (d:ℝ) * hinge q x) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have e := (hinge_lip q).dist_le_mul x y
      simp only [NNReal.coe_one,one_mul,Real.dist_eq] at e
      rw [Real.dist_eq,← mul_sub,abs_mul,Real.dist_eq,coe_nnNorm,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left e (abs_nonneg _)
    exact h.add ih

lemma test_lip (s : Code) : LipschitzWith (total s.2) (test s) := by
  have h := (LipschitzWith.const (s.1:ℝ) (α := ℝ)).add (pieces_lip s.2)
  rw [zero_add] at h
  exact h

/-- Interpolating from a previous knot. Adding the change of slope at
q leaves the old part unchanged and continues with the new slope d. -/
lemma next_segment (a b d q : ℚ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (a:ℝ) + b*x + ((d-b:ℚ):ℝ) * hinge q x =
      if x ≤ q then (a:ℝ) + b*x else (a:ℝ) + b*q + d*(x-q) := by
  rw [hinge_eval hx]
  split
  · rename_i h
    rw [max_eq_right (sub_nonpos.mpr h),mul_zero,add_zero]
  · rename_i h
    rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h)),Rat.cast_sub]
    ring

end
end BLBC.Sweep.RationalPL
