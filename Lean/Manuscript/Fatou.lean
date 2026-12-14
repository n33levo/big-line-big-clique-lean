import Manuscript.Positive

/-! First take the limit at fixed R by truncation. Apply Fatou a second
time on the stationary probability space. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

variable {P : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {ε : ℝ} {f : C(Ends,ℝ)}


lemma first_fatou {ρ : ℕ → ProbabilityMeasure Process} {f : Process → ℝ}
    {c : ℕ → ℝ≥0∞} {I : ℝ≥0∞}
    (ht : Tendsto ρ atTop (𝓝 π)) (hm : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hc : ∀ᵐ x ∂(π : Measure Process), ContinuousAt f x)
    (hi : Tendsto c atTop (𝓝 I))
    (hb : ∀ᶠ n in atTop, value (ρ n : Measure Process) f ≤ c n) :
    value (π : Measure Process) f ≤ I := by
  let _ := TopologicalSpace.metrizableSpaceMetric Process
  have ht' : Tendsto (fun k : ℕ => value (π : Measure Process) (fun x => min (f x) k))
      atTop (𝓝 (value (π : Measure Process) f)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun k => (hm.min measurable_const).ennreal_ofReal.aemeasurable
    · exact ae_of_all _ (fun x _ _ h => ENNReal.ofReal_le_ofReal
        (min_le_min le_rfl (Nat.cast_le.mpr h)))
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))]
        with k hk using congrArg ENNReal.ofReal (min_eq_left hk).symm
  refine le_of_tendsto ht' (.of_forall fun k =>
    le_of_tendsto_of_tendsto (truncated_limit ht hm hp hc (Nat.cast_nonneg k)) hi ?_)
  filter_upwards [hb] with n hn
  exact le_trans (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _)) hn

lemma second_fatou {u : ℕ → Process → ℝ} {c : ℕ → ℝ≥0∞} (hu : ∀ k, Measurable (u k))
    (hc : Tendsto c atTop (𝓝 0)) (hb : ∀ k, value (π : Measure Process) (u k) ≤ c k) :
    ∀ᵐ ω ∂(π : Measure Process), ∀ a : ℝ, Tendsto (fun k => u k ω) atTop (𝓝 a) → a ≤ 0 := by
  let v := fun k ω => ENNReal.ofReal (u k ω)
  have hv : ∀ k, Measurable (v k) := fun k => (hu k).ennreal_ofReal
  have h : (∫⁻ ω, liminf (fun k => v k ω) atTop ∂(π : Measure Process)) = 0 := by
    exact le_antisymm ((lintegral_liminf_le hv).trans
      ((liminf_le_liminf (.of_forall hb)).trans hc.liminf_eq.le)) bot_le
  filter_upwards [(lintegral_eq_zero_iff (Measurable.liminf hv)).mp h] with ω hw a ha
  exact ENNReal.ofReal_eq_zero.mp ((ENNReal.tendsto_ofReal ha).liminf_eq.symm.trans hw)


end
end BLBC.Sweep.Local.Manuscript
