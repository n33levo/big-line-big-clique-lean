import Manuscript.Strip
import Manuscript.L2
/-! Page 32. The actual smoothed fields converge strongly on a fixed
strip, where the range of matrix fields in L² is closed. -/
namespace BLBC.Sweep.Fields.Manuscript
open Classical MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000
open Layers Second ProbabilityTheory

variable {ξ : Measure ℝ} {f w : Pt → Pt} {x y u v a b c d r M : ℝ}

lemma inner_unit {k : ℕ} (h : y ∈ inner k) : y ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith [h.1,radius_pos k],by linarith [h.2,radius_pos k]⟩

lemma radius_anti : Antitone radius := by
  intro k n h
  unfold radius
  gcongr

lemma inner_increasing : Monotone inner := by
  intro k n h z hz
  have := radius_anti h
  exact ⟨by linarith [hz.1],by linarith [hz.2]⟩

lemma smooth_bound {k n : ℕ} (h : BoundedAt w (radius k) M x)
    (hy : y ∈ inner k) (hk : k ≤ n) : ‖smooth w n x y‖ ≤ M := by
  have h₁ : ∀ᵐ t ∂(volume : Measure ℝ), ‖term w n x y t‖ ≤ weight n t * M := by
    filter_upwards [(Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving.ae h]
      with t ht
    by_cases he : weight n t = 0
    · simp [term,he]
    have hn := radius_anti hk
    obtain ⟨hl,hu⟩ := abs_lt.mp (weight_radius he)
    have h' : y-t ∈ Strip (radius k) :=
      ⟨by linarith [hy.1,radius_pos k],by linarith [hy.2,radius_pos k]⟩
    have h'' : y-t ∈ Strip (radius n) :=
      ⟨by linarith [h'.1],by linarith [h'.2]⟩
    have hw : 0 ≤ weight n t := (bump n).nonneg_normed t
    rw [term,trunc,Set.indicator_of_mem h'',norm_smul,Real.norm_eq_abs,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (ht h') hw
  rw [smooth_eq]
  apply (norm_integral_le_of_norm_le ((bump n).integrable_normed.mul_const M) h₁).trans
  rw [integral_mul_const,ContDiffBump.integral_normed,one_mul]

theorem field_on_inner [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) (k : ℕ) :
    ∃ M, ∀ᵐ x ∂ξ, ∀ᵐ y ∂(volume : Measure ℝ), y ∈ inner k → w (x,y) = asField M (x,y) := by
  choose A hA using smoothed_projective hw hc
  obtain ⟨M,hM⟩ := strip_bound hw hc (radius_pos k) (by linarith [radius_small k])
  let μ := ξ.prod (volume.restrict (inner k))
  have sub : (volume.restrict (inner k) : Measure ℝ) ≤ unitVolume :=
    Measure.restrict_mono (fun _ h => inner_unit h) le_rfl
  let : IsFiniteMeasure (volume.restrict (inner k) : Measure ℝ) :=
    ⟨(sub univ).trans_lt (measure_lt_top _ _)⟩
  have hμ : ∀ᵐ z ∂μ, z ∈ square := by
    apply (Measure.ae_prod_iff_ae_ae square_compact.measurableSet).mpr
    filter_upwards [hc] with x hx
    filter_upwards [ae_restrict_mem (μ := volume) (s := inner k) measurableSet_Ioo] with y hy
    exact ⟨hx.1,inner_unit hy⟩
  have hb : ∀ᵐ z ∂μ, ‖w z‖ ≤ max M 0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hw.norm measurable_const)).mpr
    filter_upwards [hc] with x hx
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hM x hx] with y hy h
    exact (hy (inner_sub h)).trans (le_max_left _ _)
  let B := fun n => A (n+k)
  have ha (n : ℕ) : ∀ᵐ z ∂μ, ‖asField (B n) z‖ ≤ max M 0 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_le (field_cont (B n)).measurable.norm measurable_const)).mpr
    filter_upwards [ready_ae hw hc] with x hx
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards with y hy
    dsimp only [B]
    rw [← hA _ x hx _ (inner_increasing (Nat.le_add_left k n) hy)]
    exact smooth_bound ((hM x hx.1).mono (le_max_left M 0)) hy (Nat.le_add_left k n)
  have ht : ∀ᵐ z ∂μ, Tendsto (fun n => asField (B n) z - w z) atTop (𝓝 0) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto (𝓝 (0:Pt))
      (f := fun n z => asField (B n) z - w z)
      (fun n => (field_cont (B n)).measurable.sub hw))).mpr
    filter_upwards [ready_ae hw hc] with x hx
    filter_upwards [ae_mono sub hx.converges,ae_restrict_mem (μ := volume) (s := inner k)
      measurableSet_Ioo] with y hy h
    have hh := (hy.comp (tendsto_add_atTop_nat k)).sub_const (w (x,y))
    rw [sub_self] at hh
    apply hh.congr'
    exact Eventually.of_forall fun n => congrArg (· - w (x,y))
      (hA _ x hx y (inner_increasing (Nat.le_add_left k n) h))
  obtain ⟨N,hN⟩ := closed_L2 μ hμ hw B _ ha hb ht
  refine ⟨N,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hN] with x hx
  exact (ae_restrict_iff' measurableSet_Ioo).mp hx

end
end BLBC.Sweep.Fields.Manuscript
