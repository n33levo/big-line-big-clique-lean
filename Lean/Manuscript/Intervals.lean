import BLBC.Section10.Closure

/-! Page 31. The exceptional slopes of an entire positive-mass interval. -/
namespace BLBC.Sweep.Fields.Manuscript
open Classical MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000
open Layers Second ProbabilityTheory

variable {ξ : Measure ℝ} {f w : Pt → Pt} {x y u v a b c d r M : ℝ}

def tail (w : Pt → Pt) (M : ℝ) := {z | M < ‖w z‖}
def bad (w : Pt → Pt) (x y M : ℝ) (I : Set ℝ) :=
  {p : Pt | p.1 ∈ I ∧ p.2 ∈ badSlopes w x y p.1 M}
def lost (ξ : Measure ℝ) (w : Pt → Pt) (x y M : ℝ) (I : Set ℝ) :=
  {c | ξ I ≤ ξ ((fun u => (u,c)) ⁻¹' bad w x y M I)}

lemma global_tail [IsProbabilityMeasure ξ] (hw : Measurable w) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (ξ.prod unitVolume) (tail w n) < ε := by
  let s := fun n : ℕ => tail w n
  have hs (n) : MeasurableSet (s n) := measurableSet_lt measurable_const hw.norm
  have ht : Antitone s := fun _ _ h _ hz => lt_of_le_of_lt (Nat.cast_le (α := ℝ) |>.mpr h) hz
  have h0 : ⋂ n, s n = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt ‖w z‖
    exact hn.not_gt (Set.mem_iInter.mp hz n)
  have h := tendsto_measure_iInter_atTop (μ := ξ.prod unitVolume)
    (fun n => (hs n).nullMeasurableSet) ht ⟨0,measure_ne_top _ _⟩
  rw [h0,measure_empty] at h
  exact h.eventually_lt_const he

lemma bad_meas (hw : Measurable w) {I : Set ℝ} (hi : MeasurableSet I) :
    MeasurableSet (bad w x y M I) := by
  let Y := fun p : Pt => y + p.2*(p.1-x)
  have hY : Measurable Y := by unfold Y; fun_prop
  exact (measurable_fst hi).inter ((hY measurableSet_Icc).inter
    (measurableSet_lt measurable_const (hw.comp (measurable_fst.prodMk hY)).norm))

lemma bad_integral [IsProbabilityMeasure ξ] (hw : Measurable w) {I : Set ℝ}
    (hi : MeasurableSet I) (hd : 0 < d) (hx : ∀ u ∈ I, d ≤ |u-x|) :
    ENNReal.ofReal d * (ξ.prod volume) (bad w x y M I) ≤ (ξ.prod unitVolume) (tail w M) := by
  have ht : MeasurableSet (tail w M) := measurableSet_lt measurable_const hw.norm
  have hm := bad_meas (x := x) (y := y) (M := M) hw hi
  rw [Measure.prod_apply hm,Measure.prod_apply ht,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hm)]
  apply lintegral_mono
  intro u
  dsimp only
  by_cases hu : u ∈ I
  · have e : Prod.mk u ⁻¹' bad w x y M I = badSlopes w x y u M := by ext; simp [bad,hu]
    have h : unitVolume (Prod.mk u ⁻¹' tail w M) = volume (large w u M) := by
      rw [unitVolume,Measure.restrict_apply (measurable_prodMk_left ht),Set.inter_comm]
      rfl
    rw [e,h]
    have hp := hd.trans_le (hx u hu)
    change ENNReal.ofReal d * volume
      ((fun c => c*(u-x)) ⁻¹' ((fun z => y+z) ⁻¹' large w u M)) ≤ _
    rw [Real.volume_preimage_mul_right (abs_pos.mp hp),measure_preimage_add,abs_inv,
      ← mul_assoc,← ENNReal.ofReal_mul hd.le]
    apply mul_le_of_le_one_left zero_le
    exact ENNReal.ofReal_le_one.mpr (by rw [← div_eq_mul_inv]; exact (div_le_one hp).mpr (hx u hu))
  · have e : Prod.mk u ⁻¹' bad w x y M I = ∅ := by ext; simp [bad,hu]
    simp [e]

lemma lost_small [IsProbabilityMeasure ξ] (hw : Measurable w) {I : Set ℝ}
    (hi : MeasurableSet I) (hp : 0 < ξ I) (hd : 0 < d) (hx : ∀ u ∈ I, d ≤ |u-x|)
    (ht : (ξ.prod unitVolume) (tail w M) < ENNReal.ofReal d * (ξ I * ENNReal.ofReal (r/4))) :
    volume (lost ξ w x y M I) ≤ ENNReal.ofReal (r/4) := by
  have hm := bad_meas (x := x) (y := y) (M := M) hw hi
  apply (ENNReal.mul_le_mul_iff_right hp.ne' (measure_ne_top _ _)).mp
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top).mp
  refine le_trans ?_ ((bad_integral (y := y) hw hi hd hx).trans ht.le)
  refine mul_le_mul' le_rfl ?_
  rw [Measure.prod_apply_symm hm]
  exact mul_meas_ge_le_lintegral (measurable_measure_prodMk_right hm) _

lemma recover {I : Set ℝ} (hc : c ∉ lost ξ w x y M I)
    (h : ∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1 ∧ AtHeight f w x y u c) :
    ∃ u ∈ I, u ∈ Icc (0:ℝ) 1 ∧ AtHeight f w x y u c ∧ c ∉ badSlopes w x y u M := by
  by_contra hn
  apply hc
  apply measure_mono_ae
  filter_upwards [h] with u hu hi
  exact ⟨hi,by_contra fun he => hn ⟨u,hi,hu.1,hu.2,he⟩⟩

end
end BLBC.Sweep.Fields.Manuscript
