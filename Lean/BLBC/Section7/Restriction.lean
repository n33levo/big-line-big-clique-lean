import BLBC.Section7.Ordered

/-!
# Weak convergence of finite measures restricted to continuity sets
-/
namespace BLBC.Sweep.Second
open MeasureTheory Set Topology Filter BoundedContinuousFunction
open scoped NNReal
noncomputable section

variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {S : Set E}

omit [MeasurableSpace E] [BorelSpace E] in
lemma cont_off_boundary (f : E →ᵇ ℝ) {x : E} (hx : x ∉ frontier S) :
    ContinuousAt (S.indicator f) x := by
  by_cases hc : x ∈ closure S
  · have hi : x ∈ interior S := by_contra fun h => hx ⟨hc,h⟩
    apply f.continuous.continuousAt.congr
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy using (indicator_of_mem hy _).symm
  · apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hc] with y hy
    exact (indicator_of_notMem (show y ∉ S from fun h => hy (subset_closure h)) _).symm

lemma prob_restrict {μ : ProbabilityMeasure E} {ν : ℕ → ProbabilityMeasure E}
    (ht : Tendsto ν atTop (𝓝 μ)) (hs : MeasurableSet S) (hz : (μ : Measure E) (frontier S) = 0) :
    Tendsto (fun n => (ν n).toFiniteMeasure.restrict S) atTop (𝓝 (μ.toFiniteMeasure.restrict S)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hm := f.continuous.measurable.indicator hs
  have he (x : E) : clamp ‖f‖ (norm_nonneg _) (S.indicator f x) = S.indicator f x := by
    have h : ‖S.indicator f x‖ ≤ ‖f‖ := by
      by_cases h : x ∈ S
      · rw [indicator_of_mem h]
        exact f.norm_coe_le_norm _
      · simp [h]
    rw [Real.norm_eq_abs,abs_le] at h
    exact (congrArg (min · ‖f‖) (max_eq_left h.1)).trans (min_eq_left h.2)
  have hc : ∀ᵐ x ∂(μ : Measure E), Tendsto (fun z : ℕ × E => S.indicator f z.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (S.indicator f x)) :=
    (measure_eq_zero_iff_ae_notMem.mp hz).mono fun _ hx =>
      (cont_off_boundary f hx).tendsto.comp tendsto_snd
  have h := varying_integral ht (fun _ => hm) hm hc (clamp ‖f‖ (norm_nonneg _))
  simp only [he,integral_indicator hs] at h
  exact h

variable [Nonempty E]

omit [MetricSpace E] [BorelSpace E] in
lemma restrict_scaled (μ : FiniteMeasure E) (S : Set E) :
    μ.restrict S = μ.mass • (μ.normalize.toFiniteMeasure.restrict S) := by
  have he : (μ : Measure E) = μ.mass • (μ.normalize : Measure E) :=
    congrArg (fun m : FiniteMeasure E => (m : Measure E)) μ.self_eq_mass_smul_normalize
  apply Subtype.ext
  change (μ : Measure E).restrict S = μ.mass • (μ.normalize : Measure E).restrict S
  rw [he,Measure.restrict_smul]

theorem restrict_limit {μ : FiniteMeasure E} {ν : ℕ → FiniteMeasure E}
    (ht : Tendsto ν atTop (𝓝 μ)) (hs : MeasurableSet S) (hz : (μ : Measure E) (frontier S) = 0) :
    Tendsto (fun n => (ν n).restrict S) atTop (𝓝 (μ.restrict S)) := by
  by_cases hu : μ = 0
  · subst μ
    rw [(FiniteMeasure.restrict_eq_zero_iff _ S).mpr rfl]
    apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht.mass
      (fun _ => bot_le) (fun n => by rw [FiniteMeasure.restrict_mass]; exact (ν n).apply_le_mass _)
  have hb : (μ.normalize : Measure E) (frontier S) = 0 := by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      μ.normalize_eq_of_ne_zero hu,(FiniteMeasure.null_iff_toMeasure_null _ _).mpr hz,mul_zero]
    rfl
  have h := prob_restrict (FiniteMeasure.tendsto_normalize_of_tendsto ht hu) hs hb
  rw [restrict_scaled μ S]
  exact (ht.mass.smul h).congr' (Eventually.of_forall fun n => (restrict_scaled (ν n) S).symm)

end
end BLBC.Sweep.Second
