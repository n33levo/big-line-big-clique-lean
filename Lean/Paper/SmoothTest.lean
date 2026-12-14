import Paper.FirstMoment
import BLBC.Section8.LocalFormulas

/-! §11.3, page 23. Use the same compactly supported smooth kernel of
integral one for testing the linear gradient and the determinant.
A larger cone bounds the number of tiles in the error term. -/
namespace BLBC.Sweep.Local.Paper.Smooth
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal ContDiff
noncomputable section
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 900000
attribute [local instance] Jacobian.Manuscript.haar

def bump := Jacobian.Manuscript.k 0

theorem smooth : ContDiff ℝ ∞ bump := (Jacobian.Manuscript.kernel 0).contDiff_normed
theorem compact : HasCompactSupport bump := (Jacobian.Manuscript.kernel 0).hasCompactSupport_normed
theorem unit : (∫ x, bump x) = 1 := Jacobian.Manuscript.k_sum _
lemma positive : 0 < ∫ x, bump x := by rw [unit]; norm_num

lemma vanishes {x : Pt} (h : 1 ≤ ‖x‖) : bump x = 0 := by
  by_contra he
  linarith [Jacobian.Manuscript.k_rad (n := 0) (y := x) he]

private theorem has_constant : ∃ K, LipschitzWith K bump :=
  ContDiff.lipschitzWith_of_hasCompactSupport compact smooth (by simp)

def K : ℝ≥0 := Classical.choose has_constant
lemma lip : LipschitzWith K bump := Classical.choose_spec has_constant

def weight (f : C(Details,ℝ)) (z : Marked) := bump z.1 * f z.2

lemma weight_cont (f : C(Details,ℝ)) : Continuous (weight f) :=
  (lip.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)

lemma weight_compact (f : C(Details,ℝ)) : HasCompactSupport (weight f) := by
  apply (spatial_compact 1).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (spatial_compact _).isClosed
  intro z hz
  change ‖z.1‖ ≤ 1
  exact le_of_not_gt fun h => hz (by rw [weight,vanishes h.le,zero_mul])

variable {P : Finset Pt} {p : Index} {R L : ℕ} {q : Pt}
  (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ x ∈ P, x ∈ square)

include hs in
lemma oscillation (hl : LineBound P L) (hn : 0 < P.card) (hR : 0 < R) (hL : L ≤ R)
    {x : Pt} (h : x ∈ patchAt P R q p) :
    dist (bump x) (bump (tagAt P R q p)) ≤ K * (L / (R:ℝ)) * cone 3 (tagAt P R q p) := by
  have hd := tagAt_dist hs hl hn hR h
  have hu : L / (R:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hL)
  by_cases he : ‖tagAt P R q p‖ ≤ 2
  · refine (lip.dist_le_mul _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left hd K.coe_nonneg).trans ?_
    apply le_mul_of_one_le_right (by positivity)
    exact le_max_of_le_left (by linarith)
  · have ht := norm_sub_norm_le (tagAt P R q p) x
    rw [← dist_eq_norm,dist_comm] at ht
    rw [vanishes (x := x) (by linarith),vanishes (by linarith),dist_self]
    exact mul_nonneg (by positivity) (cone_pos _ _)

include hx hs in
lemma per_tile (hl : LineBound P L) (hR : 0 < R) (hL : L ≤ R) (hp : p ∈ pairs P)
    (q : Pt) (i j : Test) :
    |(∫ x in patchAt P R q p, bump x) * ratio i j p -
      bump (tagAt P R q p) * wedge (test i) (test j) p.1.1 p.2.1 / (R:ℝ)^2| ≤
        (K * (L / (R:ℝ)) * factor i j) * (cone 3 (tagAt P R q p) / (R:ℝ)^2) := by
  have hn : 0 < P.card := card_pos.mpr ⟨_,(mem_pairs.mp hp).1⟩
  have hg : 0 < spread p := sub_pos.mpr
    (Second.increasing hx _ (mem_pairs.mp hp).1 _ (mem_pairs.mp hp).2.1 (mem_pairs.mp hp).2.2)
  let S := patchAt P R q p
  let a := tagAt P R q p
  have hf := patchAt_finite hp hR q
  have he : bump a * wedge (test i) (test j) p.1.1 p.2.1 / (R:ℝ)^2 =
      (∫ _ in S, bump a) * ratio i j p := by
    rw [setIntegral_const,smul_eq_mul,patchAt_area hx hp hR,ratio]
    field_simp
  rw [he,← sub_mul,abs_mul,← integral_sub
    (lip.continuous.continuousOn.integrableOn_compact (patchAt_compact hp hR q))
    (integrableOn_const hf.ne),← Real.norm_eq_abs]
  have hb : ‖∫ x in S, bump x - bump a‖ ≤ K * (L / (R:ℝ)) * cone 3 a * volume.real S := by
    apply norm_setIntegral_le_of_norm_le_const hf
    intro x h
    rw [← dist_eq_norm]
    exact oscillation hs hl hn hR hL h
  refine (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans ?_
  rw [patchAt_area hx hp hR,ratio,abs_div,abs_of_pos hg]
  refine le_trans (b := K * (L / (R:ℝ)) * cone 3 a * (spread p / (R:ℝ)^2) * (factor i j / spread p)) ?_ ?_
  · have h := cone_pos 3 a
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (wedge_bound _ _ _ _) hg.le)
      (by positivity)
  exact le_of_eq (by unfold a; field_simp)

end
end BLBC.Sweep.Local.Paper.Smooth
