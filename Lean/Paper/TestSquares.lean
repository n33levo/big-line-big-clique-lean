import Paper.Squares
import BLBC.Section8.Stairs

/-! Step approximation on the rational squares, for the gradient part
of Lemma 11.1. The error bound is uniform in the blow-down index. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset Spatial Manuscript Jacobian.Paper
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 3500
attribute [local instance] Jacobian.Manuscript.haar
variable {π : ProbabilityMeasure Process} {ω : Process} {i : Test} {b : Bool}
  {f : Pt → ℝ} {C : ℝ≥0}
open Jacobian.Paper renaming coord → gradComp


def sample (f : Pt → ℝ) (d : ℕ) (S : Finset Grid) (x : Pt) :=
  ∑ g ∈ S, (smallCell d g).indicator (fun _ => f (node d g)) x

lemma sample_eq (f : Pt → ℝ) (d : ℕ) (S : Finset Grid) (x : Pt) :
    sample f d S x = if cellIndex d x ∈ S then f (node d (cellIndex d x)) else 0 := by
  simp [sample,Set.indicator,smallCell_iff,eq_comm]

lemma small_finite (d : ℕ) (g : Grid) : volume (smallCell d g) ≠ ∞ := by
  rw [smallCell_volume]
  exact ENNReal.inv_ne_top.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr (denom_pos d).ne'))

lemma sample_int (f : Pt → ℝ) (d : ℕ) (S : Finset Grid) : Integrable (sample f d S) :=
  integrable_finsetSum _ fun g _ =>
    (integrableOn_const (small_finite d g)).integrable_indicator (smallCell_meas d g)

lemma approximate (hf : LipschitzWith C f) (hs : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ d S, (∫ x, ‖f x - sample f d S x‖) < ε := by
  obtain ⟨R,hR⟩ := IsCompact.isBounded hs |>.exists_norm_le
  let B := closedBall (0:Pt) (1+R)
  have ht : Tendsto (fun d : ℕ => volume.real B * ((C:ℝ) * (denom d:ℝ)⁻¹)) atTop (𝓝 0) := by
    have h : Tendsto denom atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ) |>.comp h).inv_tendsto_atTop.const_mul
      (C:ℝ)).const_mul (volume.real B)
  obtain ⟨d,hd⟩ := (ht.eventually_lt_const hε).exists
  let S := box ((denom d:ℝ)*R)
  let r := (C:ℝ) * (denom d:ℝ)⁻¹
  have hb : MeasurableSet B := measurableSet_closedBall
  have hbi : Integrable (B.indicator (fun _ => r)) :=
    (integrableOn_const (isCompact_closedBall (0:Pt) (1+R)).measure_lt_top.ne).integrable_indicator hb
  refine ⟨d,S,lt_of_le_of_lt (integral_mono
    ((hf.continuous.integrable_of_hasCompactSupport hs).sub (sample_int f d S)).norm hbi ?_) ?_⟩
  · intro x
    change ‖f x - sample f d S x‖ ≤ _
    rw [sample_eq]
    have hin (hx : f x ≠ 0) : x ∈ B ∧ cellIndex d x ∈ S := by
      have hx' := hR x (subset_tsupport f hx)
      refine ⟨mem_closedBall.mpr (by rw [dist_zero_right]; linarith),grid_mem ?_⟩
      rw [norm_smul,Real.norm_natCast]
      exact mul_le_mul_of_nonneg_left hx' (by positivity)
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      split
      · rw [← dist_eq_norm]
        exact (hf.dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left (near_node d x) C.coe_nonneg)
      · next hn =>
        rw [show f x = 0 from by_contra fun h => hn (hin h).2,sub_zero,norm_zero]
        unfold r; positivity
    · have hn : f (node d (cellIndex d x)) = 0 := by
        by_contra h
        apply hx
        rw [mem_closedBall,dist_zero_right]
        exact (norm_le_norm_sub_add _ _).trans (add_le_add
          (by rw [← dist_eq_norm]; exact mesh_dist _ _) (hR _ (subset_tsupport _ h)))
      simp [Set.indicator_of_notMem hx,hn,show f x = 0 from by_contra fun h => hx (hin h).1]
  · rw [integral_indicator hb,setIntegral_const,smul_eq_mul]
    exact hd

lemma sample_pair (f : Pt → ℝ) (d : ℕ) (S : Finset Grid) {u : Pt → ℝ}
    (hu : ∀ g, IntegrableOn u (smallCell d g)) :
    (∫ x, sample f d S x * u x) = ∑ g ∈ S, f (node d g) * ∫ x in smallCell d g, u x := by
  have h (g) : Integrable ((smallCell d g).indicator (fun x => f (node d g) * u x)) :=
    IntegrableOn.integrable_indicator ((hu g).const_mul _) (smallCell_meas d g)
  have hv (g) (x : Pt) : (smallCell d g).indicator (fun _ => f (node d g)) x * u x =
      (smallCell d g).indicator (fun x => f (node d g) * u x) x := by
    by_cases h : x ∈ smallCell d g <;> simp [h]
  simp only [sample,Finset.sum_mul,hv]
  rw [integral_finsetSum _ fun g _ => h g]
  simp_rw [integral_indicator (smallCell_meas d _),integral_const_mul]

theorem test_squares {u : ℕ → Pt → ℝ} {D : ℝ≥0} (hu : ∀ n, Measurable (u n))
    (hb : ∀ n x, ‖u n x‖ ≤ D)
    (hsq : ∀ d g, Tendsto (fun n => ∫ x in smallCell d g, u n x) atTop (𝓝 0))
    (hf : LipschitzWith C f) (hs : HasCompactSupport f) :
    Tendsto (fun n => ∫ x, f x * u n x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,S,h⟩ := approximate hf hs (show 0 < ε / 2 / (D+1) by positivity)
  have hi (n g) : IntegrableOn (u n) (smallCell d g) :=
    (integrableOn_const (C := (D:ℝ)) (small_finite d g)).mono' (hu n).aestronglyMeasurable
      (.of_forall (hb n))
  have ha : Tendsto (fun n => ∫ x, sample f d S x * u n x) atTop (𝓝 0) := by
    simp_rw [fun n => sample_pair f d S (hi n)]
    simpa using tendsto_finsetSum S (fun g _ => (hsq d g).const_mul (f (node d g)))
  filter_upwards [Metric.tendsto_nhds.mp ha _ (half_pos hε)] with n hn
  apply (dist_triangle _ (∫ x, sample f d S x * u n x) _).trans_lt
  have he := estimate (hf.continuous.integrable_of_hasCompactSupport hs)
    (sample_int f d S) (hu n) (hb n)
  have h' := (lt_div_iff₀ (by positivity : 0 < (D:ℝ)+1)).mp h
  have h0 : 0 ≤ ∫ x, ‖f x - sample f d S x‖ := by positivity
  linarith only [h',h0,hn,he]

end
end BLBC.Sweep.Local.Paper
