import BLBC.Section8.ZoomSum

/-!
# A compactly supported majorant for the local Jacobian error
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


def cone (a : ℝ) (x : Pt) := max (a - ‖x‖) 0

lemma cone_lip (a : ℝ) : LipschitzWith 1 (cone a) := by
  apply LipschitzWith.max_const
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_sub_left,NNReal.coe_one,one_mul]
  exact dist_norm_norm_le _ _

lemma cone_pos (a : ℝ) (x : Pt) : 0 ≤ cone a x := le_max_right _ _
lemma cone_zero {a : ℝ} {x : Pt} (h : a ≤ ‖x‖) : cone a x = 0 :=
  max_eq_right (sub_nonpos.mpr h)

lemma cone_compact (a : ℝ) : HasCompactSupport (cone a) := by
  apply (isCompact_closedBall (0:Pt) a).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (cone_zero h.le)

lemma cone_mass : 0 < ∫ x, cone 1 x :=
  (cone_lip 1).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (cone_compact 1) (cone_pos 1) (x := 0) (by simp [cone])

def wedgeMark (i j : Test) : C(Details,ℝ) :=
  ⟨fun z => wedge (test i) (test j) (pairAbscissas z).1 (pairAbscissas z).2,by
    have := pairAbscissas_cont
    unfold wedge
    fun_prop⟩

def factor (i j : Test) := 2 * ‖test i‖ * ‖test j‖

def weight (a : ℝ) (f : C(Details,ℝ)) (z : Marked) := cone a z.1 * f z.2

lemma weight_cont (a : ℝ) (f : C(Details,ℝ)) : Continuous (weight a f) :=
  ((cone_lip a).continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)

lemma weight_compact (a : ℝ) (f : C(Details,ℝ)) : HasCompactSupport (weight a f) := by
  apply (spatial_compact a).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (spatial_compact a).isClosed
  intro z hz
  change ‖z.1‖ ≤ a
  exact le_of_not_gt fun h => hz (by rw [weight,cone_zero h.le,zero_mul])

variable {P : Finset Pt} {p : Index} {R L : ℕ} {q : Pt}
  (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ x ∈ P, x ∈ square)

include hs in
lemma cone_oscillation (hl : LineBound P L) (hn : 0 < P.card) (hR : 0 < R) (hL : L ≤ R)
    {x : Pt} (h : x ∈ patchAt P R q p) :
    dist (cone 1 x) (cone 1 (tagAt P R q p)) ≤ L / (R:ℝ) * cone 3 (tagAt P R q p) := by
  have hd := tagAt_dist hs hl hn hR h
  have hu : L / (R:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hL)
  by_cases he : ‖tagAt P R q p‖ ≤ 2
  · refine ((cone_lip 1).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one,one_mul]
    exact hd.trans (le_mul_of_one_le_right (by positivity) (le_max_of_le_left (by linarith)))
  · have ht := norm_sub_norm_le (tagAt P R q p) x
    rw [← dist_eq_norm,dist_comm] at ht
    rw [cone_zero (x := x) (by linarith),cone_zero (by linarith),dist_self]
    exact mul_nonneg (by positivity) (cone_pos _ _)

include hx hs in
lemma per_tile (hl : LineBound P L) (hR : 0 < R) (hL : L ≤ R) (hp : p ∈ pairs P)
    (q : Pt) (i j : Test) :
    |(∫ x in patchAt P R q p, cone 1 x) * ratio i j p -
      cone 1 (tagAt P R q p) * wedge (test i) (test j) p.1.1 p.2.1 / (R:ℝ)^2| ≤
        (L / (R:ℝ) * factor i j) * (cone 3 (tagAt P R q p) / (R:ℝ)^2) := by
  have hn : 0 < P.card := card_pos.mpr ⟨_,(mem_pairs.mp hp).1⟩
  have hg : 0 < spread p := sub_pos.mpr
    (Second.increasing hx _ (mem_pairs.mp hp).1 _ (mem_pairs.mp hp).2.1 (mem_pairs.mp hp).2.2)
  let S := patchAt P R q p
  let a := tagAt P R q p
  have hf := patchAt_finite hp hR q
  have he : cone 1 a * wedge (test i) (test j) p.1.1 p.2.1 / (R:ℝ)^2 =
      (∫ _ in S, cone 1 a) * ratio i j p := by
    rw [setIntegral_const,smul_eq_mul,patchAt_area hx hp hR,ratio]
    field_simp
  rw [he,← sub_mul,abs_mul,← integral_sub
    ((cone_lip 1).continuous.continuousOn.integrableOn_compact (patchAt_compact hp hR q))
    (integrableOn_const hf.ne),← Real.norm_eq_abs]
  have hb : ‖∫ x in S, cone 1 x - cone 1 a‖ ≤ L / (R:ℝ) * cone 3 a * volume.real S := by
    apply norm_setIntegral_le_of_norm_le_const hf
    intro x h
    rw [← dist_eq_norm]
    exact cone_oscillation hs hl hn hR hL h
  refine (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans ?_
  rw [patchAt_area hx hp hR,ratio,abs_div,abs_of_pos hg]
  refine le_trans (b := L / (R:ℝ) * cone 3 a * (spread p / (R:ℝ)^2) * (factor i j / spread p)) ?_ ?_
  · have h := cone_pos 3 a
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (wedge_bound _ _ _ _) hg.le)
      (by positivity)
  exact le_of_eq (by unfold a; field_simp)

end
end BLBC.Sweep.Local

