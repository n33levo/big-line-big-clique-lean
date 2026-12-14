import Proof.Transverse
import Proof.Gaps

/-! Page 30. Test the projected conditional law away from the diagonal,
then remove the gap cut-off by monotone convergence on both sides. -/
namespace BLBC.Sweep.Layers.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Local Second Spatial ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1400000

open BLBC.Sweep.Local.AsWritten (away away_meas away_mono eventually_away)
def separatedX (n : ℕ) : Set (Pt × Pt × Pt) :=
  (fun z => (z.2.1.1,z.2.2.1)) ⁻¹' away n ∪
  (fun z => (z.2.2.1,z.2.1.1)) ⁻¹' away n

lemma separatedX_meas (n : ℕ) : MeasurableSet (separatedX n) :=
  ((measurable_snd.fst.fst.prodMk measurable_snd.snd.fst) (away_meas n)).union
    ((measurable_snd.snd.fst.prodMk measurable_snd.fst.fst) (away_meas n))

def trunc (F : PairTest) (n : ℕ) := (separatedX n).indicator F

lemma trunc_mono (F : PairTest) : Monotone (trunc F) := by
  intro i j hij z
  by_cases h : z ∈ separatedX i
  · have h' : z ∈ separatedX j := h.imp (fun e => away_mono hij e) (fun e => away_mono hij e)
    simp [trunc,h,h']
  · rw [trunc,indicator_of_notMem h]
    exact bot_le

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {Q : Set Pt} {π : ProbabilityMeasure Process}

lemma product_exhaust {μ : Measure Pt} [IsProbabilityMeasure μ] (he : μ.fst = ξ)
    {F : PairTest} (hf : Measurable F) (q : Pt) :
    iid F q μ = ⨆ n, iid (trunc F n) q μ := by
  have hm (n : ℕ) : Measurable (fun z => trunc F n (q,z)) :=
    (hf.indicator (separatedX_meas n)).comp measurable_prodMk_left
  have hmono : Monotone (fun n z => trunc F n (q,z)) := fun _ _ h z => trunc_mono F h _
  unfold iid
  rw [← lintegral_iSup hm hmono]
  refine lintegral_congr_ae ?_
  filter_upwards [independent_x he] with z hz
  have h : ∀ᶠ n in atTop, (q,z) ∈ separatedX n := by
    rcases lt_or_gt_of_ne hz with h|h
    · exact (eventually_away (p := (z.1.1,z.2.1)) h).mono fun _ e => Or.inl e
    · exact (eventually_away (p := (z.2.1,z.1.1)) h).mono fun _ e => Or.inr e
  obtain ⟨n,hn⟩ := h.exists
  refine le_antisymm (le_iSup_of_le n ?_) (iSup_le fun i => ?_)
  · simp [trunc,hn]
  · by_cases hi : (q,z) ∈ separatedX i
    · simp [trunc,hi]
    · rw [trunc,indicator_of_notMem hi]
      exact bot_le

lemma averaged_exhaust {μ : Process → Measure Pt} {F : PairTest} (hf : Measurable F)
    (he : ∀ᵐ ω ∂(π : Measure Process), IsProbabilityMeasure (μ ω) ∧ (μ ω).fst = ξ)
    (hm : ∀ n, AEMeasurable (fun ω => iid (trunc F n) ω.1 (μ ω)) (π : Measure Process)) :
    (∫⁻ ω, iid F ω.1 (μ ω) ∂(π : Measure Process)) =
      ⨆ n, ∫⁻ ω, iid (trunc F n) ω.1 (μ ω) ∂(π : Measure Process) := by
  rw [← lintegral_iSup' hm (ae_of_all _ fun _ _ _ h =>
    lintegral_mono fun _ => trunc_mono F h _)]
  apply lintegral_congr_ae
  filter_upwards [he] with ω h
  have := h.1
  exact product_exhaust h.2 hf _

variable (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1)
  (hc : (π : Measure Process).map Prod.fst = Local.centers Q) (hQ : MeasurableSet Q)
  (ha : Local.average π = target Q (pairLaw ξ κ))
  (hp : ∀ᵐ ω ∂(π : Measure Process), pairCount (component π ω) = gapProduct ξ (intensityScale ξ)
    ∧ OnLine ξ ω (component π ω))

include hξ hc hQ ha hp

theorem conditional_product {F : PairTest} (hf : Measurable F) :
    (∫⁻ ω, iid F ω.1 (inferred ξ π ω) ∂(π : Measure Process)) =
    (∫⁻ ω, iid F ω.1 (original ξ κ (inverse ξ ω.1)) ∂(π : Measure Process)) := by
  have h (n : ℕ) : Measurable (trunc F n) := hf.indicator (separatedX_meas n)
  have hL (n : ℕ) : localMean π (weighted ξ (trunc F n)) =ᵐ[(π : Measure Process)]
      fun ω => iid (trunc F n) ω.1 (inferred ξ π ω) := by
    filter_upwards [hp,same_center π] with ω hω he
    obtain ⟨a,hm⟩ := hω.2
    rw [inferred_model hξ he hω.1 hm,graph_mean hξ he hω.1 hm (h n)]
  have hR (n : ℕ) (ω : Process) :
      mean ξ κ (onData (weighted ξ (trunc F n))) ω.1 =
      iid (trunc F n) ω.1 (original ξ κ (inverse ξ ω.1)) :=
    original_mean hξ κ (h n) _
  have ho : ∀ᵐ ω ∂(π : Measure Process), IsProbabilityMeasure (original ξ κ (inverse ξ ω.1)) ∧
      (original ξ κ (inverse ξ ω.1)).fst = ξ :=
    ae_of_all _ fun _ => ⟨inferInstance,original_fst _ _ _⟩
  rw [averaged_exhaust hf ((inferred_ae hξ hp).mono fun _ h => ⟨h.1,h.2.1⟩)
    (fun n => (localMean_meas π (weighted_meas ξ (h n))).aemeasurable.congr (hL n)),
    averaged_exhaust (μ := fun ω => original ξ κ (inverse ξ ω.1)) hf ho
      (fun n => ((mean_meas κ (onData_meas (weighted_meas ξ (h n)))).comp
        measurable_fst).aemeasurable.congr (ae_of_all _ (hR n)))]
  apply iSup_congr
  intro n
  have hw := weighted_meas ξ (h n)
  have e := Paper.equation_11_1 hQ ha hw
  rw [← hc,lintegral_map (mean_meas κ (onData_meas hw)) measurable_fst] at e
  rw [← lintegral_congr_ae (hL n)]
  refine Eq.trans ?_ (e.trans (lintegral_congr (hR n)))
  exact lintegral_congr_ae ((same_center π).mono fun _ hω => localMean_eq hω hw)

end
end BLBC.Sweep.Layers.AsWritten
