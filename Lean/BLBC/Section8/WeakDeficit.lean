import BLBC.Section8.Charges

/-!
# Weak limits of positive deficits

Bounded truncations converge since the lengths of the finite lists
used by a block are locally constant almost everywhere. Monotone
convergence gives the inequality for the full deficit.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


lemma value_bound {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {π : ProbabilityMeasure E} {ρ : ℕ → ProbabilityMeasure E} {f : E → ℝ} {b : ℝ}
    (ht : Tendsto ρ atTop (𝓝 π)) (hm : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hc : ∀ᵐ x ∂(π : Measure E), ContinuousAt f x) (hi : Integrable f (π : Measure E))
    (hb : 0 ≤ b) (he : ∀ᶠ n in atTop, value (ρ n : Measure E) f ≤ ENNReal.ofReal b) :
    (∫ x, f x ∂(π : Measure E)) ≤ b := by
  have ht' : Tendsto (fun k : ℕ => value (π : Measure E) (fun x => min (f x) k))
      atTop (𝓝 (value (π : Measure E) f)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun k => (hm.min measurable_const).ennreal_ofReal.aemeasurable
    · exact ae_of_all _ (fun x _ _ h => ENNReal.ofReal_le_ofReal
        (min_le_min le_rfl (Nat.cast_le.mpr h)))
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))]
        with k hk using congrArg ENNReal.ofReal (min_eq_left hk).symm
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  rw [← value_integral _ hi hp]
  refine le_of_tendsto ht' (Eventually.of_forall fun k =>
    le_of_tendsto (truncated_limit ht hm hp hc (Nat.cast_nonneg k)) ?_)
  filter_upwards [he] with n hn
  exact le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (min_le_left _ _)) hn

variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {L t Δ B p K : ℕ} {ε : ℝ} {f : C(Ends,ℝ)} {Q : Set Pt}
  {m : ProbabilityMeasure Pt} {π : ProbabilityMeasure Process} [IsFiniteMeasure (average π)]

theorem weak_deficit (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ x ∈ A n, x ∈ square)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hl : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π))
    (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω)
    (hp : 0 < p) (hK : 0 < K) (he : 0 ≤ ε)
    (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ 1) (ho : oscillates f p ε) (R : ℕ) :
    (∫ ω, deficit K R B ε f ω ∂(π : Measure Process)) ≤ price Q K p R B Δ := by
  let _ := TopologicalSpace.metrizableSpaceMetric Process
  apply value_bound hl (deficit_meas _ _ _ _ _) (fun _ => le_max_right _ _)
    (hw.mono fun _ h => deficit_cont h _ _ _ _ _) (deficit_int ht _ _ _ _ _)
    (by unfold price expense; positivity)
  filter_upwards [hn.eventually (eventually_ge_atTop K)] with n h
  rw [law_map,value,lintegral_map (deficit_meas _ _ _ _ _).ennreal_ofReal (raw_meas _ _ _)]
  have hi := bill_int m (A n) K p R B Δ
  have hp' (q : Pt) : 0 ≤ bill (A n) K p R B Δ q :=
    (le_max_right _ _).trans (deficit_le (hx n) (hs n) hB hb (ha n) hp hK he hf hf' ho (v n) R q)
  refine le_trans (b := value (m : Measure Pt) (bill (A n) K p R B Δ)) ?_ ?_
  · exact lintegral_mono fun q => ENNReal.ofReal_le_ofReal
      (deficit_le (hx n) (hs n) hB hb (ha n) hp hK he hf hf' ho (v n) R q)
  rw [value_integral _ hi hp']
  exact ENNReal.ofReal_le_ofReal (bill_bound hm hv hK h p R B Δ)

end
end BLBC.Sweep.Local

