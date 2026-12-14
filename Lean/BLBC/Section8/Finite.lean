import BLBC.Section8.Slots

/-!
# Finite local lists and disappearance of deletions
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {P : Finset Pt} {Δ : ℕ}
  {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {π : ProbabilityMeasure Process}

lemma occupied_bound (hm : (m : Measure Pt) = centers Q) (hn : 0 < P.card) (D : SimpleGraph Pt)
    (w : Pt → Pt) (h : Grid) {k : ℕ} (hk : 0 < k) :
    (law m P D w : Measure Process) (occupied h k) ≤ (volume Q)⁻¹ * (k:ℝ≥0∞)⁻¹ := by
  rw [law_map,Measure.map_apply (raw_meas _ _ _) (occupied_open _ _).measurableSet,hm]
  have he := uniform_count Q hn (Finset.Subset.refl (pairs P)) (window_meas h)
  rw [window_volume,mul_one] at he
  have hc := meas_ge_le_lintegral_div (μ := centers Q)
    (count_meas P (pairs P) (window_meas h)).aemeasurable
    (show (k:ℝ≥0∞) ≠ 0 by positivity) (by finiteness)
  rw [div_eq_mul_inv] at hc
  refine le_trans (measure_mono ?_) (hc.trans (mul_le_mul_left he _))
  intro q hq
  change (k:ℝ≥0∞) ≤ ((cluster P h q).card:ℝ≥0∞)
  exact_mod_cast (occupied_iff.mp hq).le

theorem finite_ae (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (ht : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π)) :
    ∀ᵐ ω ∂(π : Measure Process), ∀ h : Grid, ∃ k : ℕ, ω ∉ occupied h k := by
  apply ae_all_iff.mpr
  intro h
  let S := {ω : Process | ∀ k, ω ∈ occupied h k}
  have hz : (π : Measure Process) S = 0 := by
    have hlim : Tendsto (fun k : ℕ => (volume Q)⁻¹ * (k:ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := (volume Q)⁻¹)
        ENNReal.tendsto_inv_nat_nhds_zero (.inr (ENNReal.inv_ne_top.mpr hv.ne'))
    refine le_bot_iff.mp (ge_of_tendsto hlim ?_)
    filter_upwards [eventually_gt_atTop 0] with k hk
    apply le_trans (measure_mono (show S ⊆ occupied h k from fun _ h => h k))
    apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht (occupied_open h k)).trans
    refine liminf_le_of_le (h := ?_)
    intro b hb
    obtain ⟨n,hb',hn'⟩ := (hb.and (hn.eventually (eventually_gt_atTop 0))).exists
    exact hb'.trans (occupied_bound hm hn' _ _ h hk)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with ω hω
  exact not_forall.mp hω

lemma removed_bound (hm : (m : Measure Pt) = centers Q) (hn : 0 < P.card)
    {D : SimpleGraph Pt} (hd : DegBound P D Δ) (w : Pt → Pt) (h : Grid) (k : ℕ) :
    (law m P D w : Measure Process) (removed h k) ≤
      (Δ:ℝ≥0∞) * (P.card:ℝ≥0∞)⁻¹ * (volume Q)⁻¹ := by
  rw [law_map,Measure.map_apply (raw_meas _ _ _) (removed_open _ _).measurableSet,hm]
  have he := deleted_moment Q hn hd (window_meas h)
  rw [window_volume,mul_one] at he
  have hc := mul_meas_ge_le_lintegral (μ := centers Q)
    (count_meas P (deletions P D) (window_meas h)) 1
  rw [one_mul] at hc
  refine le_trans (measure_mono ?_) (hc.trans he)
  intro q hq
  change 1 ≤ ((hits P (deletions P D) (window h) q).card:ℝ≥0∞)
  exact_mod_cast (show 1 ≤ _ from card_pos.mpr (removed_witness hq))

theorem no_deletions (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (ht : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π))
    (hd : ∀ n, DegBound (A n) (D n) Δ) :
    ∀ᵐ ω ∂(π : Measure Process), ∀ h k, ω ∉ removed h k := by
  have ht' : Tendsto (fun n => (Δ:ℝ≥0∞) * ((A n).card:ℝ≥0∞)⁻¹ * (volume Q)⁻¹) atTop
      (𝓝 0) := by
    have h₁ := ENNReal.Tendsto.const_mul (a := (Δ:ℝ≥0∞))
      (ENNReal.tendsto_inv_nat_nhds_zero.comp hn) (.inr (by finiteness))
    simpa [Function.comp_def] using ENNReal.Tendsto.mul_const h₁
      (.inr (ENNReal.inv_ne_top.mpr hv.ne'))
  refine ae_all_iff.mpr fun h => ae_all_iff.mpr fun k => measure_eq_zero_iff_ae_notMem.mp ?_
  refine le_bot_iff.mp ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht
    (removed_open h k)).trans ((liminf_le_liminf ?_).trans ht'.liminf_eq.le))
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n hne
  exact removed_bound hm hne (hd n) _ h k

end
end BLBC.Sweep.Local
