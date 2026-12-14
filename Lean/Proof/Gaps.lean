import Paper.Display.Conditional
import BLBC.Section8.Determination

/-! Page 24. Remove the gap first on y − x ≥ ε. Increase those sets
to x < y before adding the transpose. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Second
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1200000


def away (n : ℕ) := {p : Pt | 1/((n:ℝ)+1) ≤ p.2-p.1}

lemma away_meas (n : ℕ) : MeasurableSet (away n) :=
  measurableSet_le measurable_const (measurable_snd.sub measurable_fst)

lemma away_mono : Monotone away := by
  intro i j hij p hp
  exact le_trans (one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ)+1)
    (by exact_mod_cast Nat.add_le_add_right hij 1 : (i:ℝ)+1 ≤ (j:ℝ)+1)) hp

lemma eventually_away {p : Pt} (hp : p.1 < p.2) : ∀ᶠ n in atTop, p ∈ away n :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (sub_pos.mpr hp))

def partialWeight (S : Set Pt) (n : ℕ) :=
  (S ∩ away n).indicator (fun p => (positiveGap p)⁻¹)

lemma partial_meas {S : Set Pt} (hs : MeasurableSet S) (n : ℕ) :
    Measurable (partialWeight S n) :=
  (show Measurable (fun p => (positiveGap p)⁻¹) from positiveGap_meas.inv).indicator
    (hs.inter (away_meas n))

lemma partial_mono (S : Set Pt) : Monotone (partialWeight S) := by
  intro i j hij p
  by_cases h : p ∈ S ∩ away i
  · simp only [partialWeight,indicator_of_mem h,
      indicator_of_mem (show p ∈ S ∩ away j from ⟨h.1,away_mono hij h.2⟩)]
    exact le_rfl
  · rw [partialWeight,indicator_of_notMem h]
    exact bot_le

lemma exhaust {P : Measure Pt} (ho : ∀ᵐ p ∂P, p.1 < p.2) {S : Set Pt} (hs : MeasurableSet S) :
    (∫⁻ p in S, (positiveGap p)⁻¹ ∂P) = ⨆ n, ∫⁻ p, partialWeight S n p ∂P := by
  rw [← lintegral_iSup (partial_meas hs) (partial_mono S),← lintegral_indicator hs]
  apply lintegral_congr_ae
  filter_upwards [ho] with p hp
  obtain ⟨n,hn⟩ := (eventually_away hp).exists
  refine le_antisymm (le_iSup_of_le n ?_) (iSup_le fun i => ?_)
  · by_cases h : p ∈ S <;> simp [partialWeight,h,hn]
  · by_cases h : p ∈ S ∩ away i
    · rw [partialWeight,indicator_of_mem h,indicator_of_mem h.1]
    · rw [partialWeight,indicator_of_notMem h]
      exact bot_le

variable {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} {P : Ω → Measure Pt}

lemma average_away (hm : Measurable P) (ho : ∀ᵐ p ∂π.bind P, p.1 < p.2)
    {S : Set Pt} (hs : MeasurableSet S) :
    (∫⁻ ω, ∫⁻ p in S, (positiveGap p)⁻¹ ∂P ω ∂π) =
      ∫⁻ p in S, (positiveGap p)⁻¹ ∂π.bind P := by
  have hf (i : ℕ) : Measurable (fun ω => ∫⁻ p, partialWeight S i p ∂P ω) :=
    (Measure.measurable_lintegral (partial_meas hs i)).comp hm
  have ht : Monotone (fun i ω => ∫⁻ p, partialWeight S i p ∂P ω) :=
    fun _ _ hij _ => lintegral_mono (partial_mono S hij)
  rw [exhaust ho hs,← lintegral_congr_ae (show
    (fun ω => ⨆ n, ∫⁻ p, partialWeight S n p ∂P ω) =ᵐ[π]
    (fun ω => ∫⁻ p in S, (positiveGap p)⁻¹ ∂P ω) from
      (Measure.ae_ae_of_ae_bind hm.aemeasurable ho).mono fun _ h => (exhaust h hs).symm),
    lintegral_iSup hf ht]
  exact iSup_congr fun i => (Measure.lintegral_bind hm.aemeasurable
    (partial_meas hs i).aemeasurable).symm

theorem add_transpose (hm : Measurable P) (ho : ∀ᵐ p ∂π.bind P, p.1 < p.2) :
    π.bind (fun ω => symmetric (P ω)) = symmetric (π.bind P) := by
  ext S hs
  have h : Measurable (fun ω => symmetric (P ω)) := symmetric_meas.comp hm
  rw [Measure.bind_apply hs h.aemeasurable]
  simp_rw [symmetric_apply _ hs]
  have hd : Measurable (fun ω => ∫⁻ p in S, (positiveGap p)⁻¹ ∂P ω) := by
    simp_rw [← lintegral_indicator hs]
    exact (Measure.measurable_lintegral
      ((show Measurable (fun p => (positiveGap p)⁻¹) from positiveGap_meas.inv).indicator hs)).comp hm
  rw [lintegral_add_left hd,average_away hm ho hs,average_away hm ho (measurable_swap hs)]

open ProbabilityTheory
variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {Q : Set Pt} {ρ : ProbabilityMeasure Process}

theorem equation_11_6 (hQ : MeasurableSet Q) (ha : Local.average ρ = target Q (pairLaw ξ κ))
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) {S : Set Pt} (hs : MeasurableSet S) :
    ((ρ : Measure Process).restrict (Prod.fst ⁻¹' S)).bind
      (fun ω => symmetric (componentPairs ρ ω)) =
      Local.centers Q S • (intensityScale ξ • ξ.prod ξ) := by
  have h := Layers.Paper.restricted_mean hQ ha hξ hs
  rw [add_transpose (componentPairs_meas ρ),h,← symmetric_gap ξ (intensityScale ξ)]
  · simp only [symmetric,divided,withDensity_smul_measure,Measure.map_smul _ measurable_swap.aemeasurable,
      smul_add]
  · rw [h]
    apply Eventually.filter_mono (Measure.ae_smul_measure_le _)
    rw [gapProduct,ae_withDensity_iff positiveGap_meas]
    exact .of_forall fun p hp => lt_of_not_ge fun h =>
      hp (ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h))

end
end BLBC.Sweep.Local.AsWritten
