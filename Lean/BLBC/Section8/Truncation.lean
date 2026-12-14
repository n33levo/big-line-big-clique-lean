import BLBC.Section8.Observe

/-!
# Passing a nonnegative observable through a weak limit
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open BoundedContinuousFunction

variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {π : ProbabilityMeasure E} {ρ : ℕ → ProbabilityMeasure E} {f : E → ℝ}
  {I : ℝ≥0∞}

def value (μ : Measure E) (g : E → ℝ) := ∫⁻ x, ENNReal.ofReal (g x) ∂μ

omit [MetricSpace E] [BorelSpace E] in
lemma value_integral (μ : Measure E) (hf : Integrable f μ) (hp : ∀ x, 0 ≤ f x) :
    value μ f = ENNReal.ofReal (∫ x, f x ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hp)).symm

lemma truncated_limit (ht : Tendsto ρ atTop (𝓝 π)) (hm : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hc : ∀ᵐ x ∂(π : Measure E), ContinuousAt f x) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => value (ρ n : Measure E) (fun x => min (f x) r)) atTop
      (𝓝 (value (π : Measure E) (fun x => min (f x) r))) := by
  have he (x : E) : Second.clamp r hr (f x) = min (f x) r :=
    congrArg (min · r) (max_eq_left ((neg_nonpos.mpr hr).trans (hp x)))
  have hj (μ : ProbabilityMeasure E) : value (μ : Measure E) (fun x => min (f x) r) =
      ENNReal.ofReal (∫ x, Second.clamp r hr (f x) ∂(μ : Measure E)) := by
    simp_rw [he]
    apply value_integral _ _ (fun x => le_min (hp x) hr)
    exact Integrable.of_bound ((hm.min measurable_const).aestronglyMeasurable) r
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hp x) hr)]
                               exact min_le_right _ _)
  simp_rw [hj]
  apply ENNReal.tendsto_ofReal
  apply Second.varying_integral ht (fun _ => hm) hm _ (Second.clamp r hr)
  exact hc.mono fun _ h => h.tendsto.comp tendsto_snd

theorem value_le (ht : Tendsto ρ atTop (𝓝 π)) (hm : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hc : ∀ᵐ x ∂(π : Measure E), ContinuousAt f x)
    (hi : Tendsto (fun n => value (ρ n : Measure E) f) atTop (𝓝 I)) :
    value (π : Measure E) f ≤ I := by
  have ht' : Tendsto (fun k : ℕ => value (π : Measure E) (fun x => min (f x) k))
      atTop (𝓝 (value (π : Measure E) f)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun k => (hm.min measurable_const).ennreal_ofReal.aemeasurable
    · exact ae_of_all _ (fun x _ _ h => ENNReal.ofReal_le_ofReal
        (min_le_min le_rfl (Nat.cast_le.mpr h)))
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))]
        with k hk using congrArg ENNReal.ofReal (min_eq_left hk).symm
  exact le_of_tendsto ht' (Eventually.of_forall fun k =>
    le_of_tendsto_of_tendsto (truncated_limit ht hm hp hc (Nat.cast_nonneg k)) hi
      (Eventually.of_forall fun n => lintegral_mono fun x =>
        ENNReal.ofReal_le_ofReal (min_le_left _ _)))

theorem value_eq (ht : Tendsto ρ atTop (𝓝 π)) (hm : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hc : ∀ᵐ x ∂(π : Measure E), ContinuousAt f x)
    (hi : Tendsto (fun n => value (ρ n : Measure E) f) atTop (𝓝 I))
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ᶠ n in atTop, ∀ᵐ x ∂(ρ n : Measure E), f x ≤ r) :
    value (π : Measure E) f = I := by
  refine le_antisymm (value_le ht hm hp hc hi) ?_
  refine (le_of_tendsto_of_tendsto hi (truncated_limit ht hm hp hc hr) ?_).trans ?_
  · filter_upwards [hb] with n hn
    exact lintegral_mono_ae (hn.mono fun x hx => by simp only [min_eq_left hx,le_refl])
  · exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (min_le_left _ _)

end
end BLBC.Sweep.Local

