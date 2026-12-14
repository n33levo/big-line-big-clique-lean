import BLBC.Section8.Translation
import Mathlib.Analysis.Convex.Measure

/-! Page 20, §10.2. A uniform bound for every measurable event. The
argument works for every compact convex window with an inscribed ball. -/
namespace BLBC.Sweep.Local.Paper
open MeasureTheory Set Metric
open scoped ENNReal symmDiff Pointwise
noncomputable section

variable {Q : Set Pt} {c : Pt} {r : ℝ}

private lemma overlap (hc : IsCompact Q) (hQ : Convex ℝ Q)
    (hb : closedBall c r ⊆ Q) (hr : 0 < r) (u : Pt) :
    (1 - 2 * (‖u‖ / r)) * volume.real Q ≤ volume.real (Q ∩ translated u ⁻¹' Q) := by
  let _ : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let t := ‖u‖ / r
  have hq : 0 ≤ volume.real Q := ENNReal.toReal_nonneg
  change (1 - 2 * t) * _ ≤ _
  by_cases h : t ≤ 1
  · have ht : 0 ≤ t := by unfold t; positivity
    have hw : c + t⁻¹ • u ∈ Q := by
      apply hb
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ht)]
      by_cases hz : u = 0
      · simp [hz,hr.le]
      unfold t
      rw [inv_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
    have hs : (fun p => p + -(t • c)) ⁻¹' ((1-t) • Q) ⊆ Q ∩ translated u ⁻¹' Q := by
      intro p hp
      obtain ⟨x,hx,hx'⟩ := hp
      change (1-t) • x = p + -(t • c) at hx'
      have he : (1-t) • x + t • c = p := by rw [hx',neg_add_cancel_right]
      have htu : t • t⁻¹ • u = u := by
        by_cases hu : u = 0
        · simp [hu]
        exact smul_inv_smul₀ (div_ne_zero (norm_ne_zero_iff.mpr hu) hr.ne') _
      constructor
      · rw [← he]
        exact hQ hx (hb (mem_closedBall_self hr.le)) (sub_nonneg.mpr h) ht (by ring)
      · change p + u ∈ Q
        have ha := hQ hx hw (sub_nonneg.mpr h) ht (by ring)
        rwa [smul_add,htu,← add_assoc,he] at ha
    have ha := measureReal_mono (μ := volume) hs
      (measure_ne_top_of_subset inter_subset_left hc.measure_lt_top.ne)
    have hrk : Module.finrank ℝ Pt = 2 := by simp [Pt,Module.finrank_prod]
    simp only [Measure.real,measure_preimage_add_right,
      Measure.addHaar_smul_of_nonneg _ (sub_nonneg.mpr h),hrk,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg (1-t))] at ha
    exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg t] :
      1 - 2*t ≤ (1-t)^2) hq) ha
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hq) ENNReal.toReal_nonneg

theorem symmetric_loss (hc : IsCompact Q) (hQ : Convex ℝ Q)
    (hb : closedBall c r ⊆ Q) (hr : 0 < r) (u : Pt) :
    volume.real ((translated u ⁻¹' Q) ∆ Q) ≤ 4 * (‖u‖ / r) * volume.real Q := by
  have hm := hc.measurableSet
  have hf : volume Q ≠ ∞ := hc.measure_lt_top.ne
  have ht := hm.preimage (translated u).continuous.measurable
  have he := (translated_preserves u).measure_preimage hm.nullMeasurableSet
  have hft : volume (translated u ⁻¹' Q) ≠ ∞ := he.trans_ne hf
  have h := measureReal_sdiff_add_inter hm hft
  have h' := measureReal_sdiff_add_inter ht hf
  have he' : volume.real (translated u ⁻¹' Q) = volume.real Q := congrArg ENNReal.toReal he
  rw [inter_comm, he'] at h
  rw [measureReal_symmDiff_eq ht hm hft hf]
  linarith [overlap hc hQ hb hr u]

/-- Uniformity in S allows the event to vary with the finite configuration. -/
theorem translation_rate (hc : IsCompact Q) (hv : 0 < volume Q) (hQ : Convex ℝ Q)
    (hb : closedBall c r ⊆ Q) (hr : 0 < r) (h : Pt) {n : ℕ} (hn : 0 < n)
    {S : Set Pt} (hs : MeasurableSet S) :
    |(centers Q).real S - (centers Q).real ((fun q => atOffset n q h) ⁻¹' S)| ≤ (4 * ‖h‖ / r) / n := by
  let u : Pt := (n:ℝ)⁻¹ • h
  let A := translated u ⁻¹' S
  let T := translated u ⁻¹' Q
  have ha : MeasurableSet A := hs.preimage (translated u).continuous.measurable
  have ht : MeasurableSet T := hc.measurableSet.preimage (translated u).continuous.measurable
  have hf : volume Q ≠ ∞ := hc.measure_lt_top.ne
  have hft : volume T ≠ ∞ :=
    ((translated_preserves u).measure_preimage hc.measurableSet.nullMeasurableSet).trans_ne hf
  have he : volume (A ∩ T) = volume (S ∩ Q) :=
    (translated_preserves u).measure_preimage (hs.inter hc.measurableSet).nullMeasurableSet
  have hp : 0 < volume.real Q := ENNReal.toReal_pos hv.ne' hf
  have hbound : |volume.real (A ∩ T) - volume.real (A ∩ Q)| ≤
      4 * (‖u‖ / r) * volume.real Q := by
    refine (abs_measureReal_sub_le_measureReal_symmDiff'
      (ha.inter ht).nullMeasurableSet (ha.inter hc.measurableSet).nullMeasurableSet
      (measure_ne_top_of_subset inter_subset_right hft)
      (measure_ne_top_of_subset inter_subset_right hf)).trans ?_
    refine le_trans ?_ (symmetric_loss hc hQ hb hr u)
    apply measureReal_mono _ (measure_symmDiff_ne_top hft hf)
    intro p hp'
    apply mem_symmDiff.mpr
    rcases mem_symmDiff.mp hp' with ⟨h₁, h₂⟩|⟨h₁, h₂⟩
    · exact Or.inl ⟨h₁.2,fun hx => h₂ ⟨h₁.1,hx⟩⟩
    · exact Or.inr ⟨h₁.2,fun hx => h₂ ⟨h₁.1,hx⟩⟩
  change |(centers Q).real S - (centers Q).real A| ≤ _
  simp only [Measure.real,centers,smul_apply,smul_eq_mul, Measure.restrict_apply hs,
    Measure.restrict_apply ha,← he,ENNReal.toReal_mul,ENNReal.toReal_inv]
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (show 0 < (volume Q).toReal from hp))]
  refine (mul_le_mul_of_nonneg_left hbound (inv_pos.mpr hp).le).trans ?_
  change (volume.real Q)⁻¹ * _ ≤ _
  unfold u
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (n:ℝ)⁻¹)]
  exact le_of_eq (by field_simp)

/-- No extra shape assumptions on the square are needed. The constant
is uniform over all measurable events and all positive sample sizes. -/
theorem event_bound (hc : IsCompact Q) (hv : 0 < volume Q) (hQ : Convex ℝ Q) (h : Pt) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ S : Set Pt, MeasurableSet S →
      |(centers Q).real S - (centers Q).real ((fun q => atOffset n q h) ⁻¹' S)| ≤ C / n := by
  let _ : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hi : (interior Q).Nonempty := by
    by_contra! he
    have hz := hQ.addHaar_frontier volume
    rw [frontier,he,sdiff_empty,hc.isClosed.closure_eq] at hz
    exact hv.ne' hz
  obtain ⟨c,hc'⟩ := hi
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc')
  exact ⟨4 * ‖h‖ / r,by positivity, fun _ hn _ hs => translation_rate hc hv hQ hb hr h hn hs⟩

end
end BLBC.Sweep.Local.Paper
