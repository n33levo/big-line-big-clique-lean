import BLBC.Section10.PointMass

/-!
# Tail bounds on fixed columns and the exceptional slopes
-/
namespace BLBC.Sweep.Fields
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Layers Second ProbabilityTheory

variable {ξ : Measure ℝ} {f w : Pt → Pt} {x y u v a b c d r M : ℝ}

def large (w : Pt → Pt) (u M : ℝ) :=
  Icc (0:ℝ) 1 ∩ {z | M < ‖w (u,z)‖}

lemma tail_small (hw : Measurable w) (u : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, volume (large w u n) ≤ ENNReal.ofReal ε := by
  let s := fun n : ℕ => large w u n
  have hs (n) : MeasurableSet (s n) := by
    change MeasurableSet (Icc (0:ℝ) 1 ∩ {z | (n:ℝ) < ‖w (u,z)‖})
    apply measurableSet_Icc.inter
    exact measurableSet_lt (measurable_const (a := (n:ℝ)))
      (show Measurable (fun z : ℝ => ‖w (u,z)‖) by fun_prop)
  have ht : Antitone s :=
    fun _ _ h _ hz => ⟨hz.1,lt_of_le_of_lt (Nat.cast_le (α := ℝ) |>.mpr h) hz.2⟩
  have hf : volume (s 0) ≠ ∞ :=
    ne_of_lt ((measure_mono (show s 0 ⊆ Icc (0:ℝ) 1 from fun _ h => h.1)).trans_lt
      isCompact_Icc.measure_lt_top)
  have h0 : ⋂ n, s n = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt ‖w (u,z)‖
    exact hn.not_gt (Set.mem_iInter.mp hz n).2
  have h := tendsto_measure_iInter_atTop (μ := volume)
    (fun n => (hs n).nullMeasurableSet) ht ⟨0,hf⟩
  rw [h0,measure_empty] at h
  exact (h.eventually_lt_const (ENNReal.ofReal_pos.mpr he)).mono (fun _ h' => h'.le)

def badSlopes (w : Pt → Pt) (x y u M : ℝ) :=
  (fun c => y+c*(u-x)) ⁻¹' large w u M

lemma bad_small (hd : 0 < d) (hu : d ≤ |u-x|)
    (hb : volume (large w u M) ≤ ENNReal.ofReal (d*(r/4))) (y : ℝ) :
    volume (badSlopes w x y u M) ≤ ENNReal.ofReal (r/4) := by
  have h := hd.trans_le hu
  change volume ((fun c => c*(u-x)) ⁻¹' ((fun z => y+z) ⁻¹' large w u M)) ≤ _
  rw [Real.volume_preimage_mul_right (abs_pos.mp h),measure_preimage_add,abs_inv]
  have hi : |u-x|⁻¹ ≤ d⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hd hu
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hi) hb).trans ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le),inv_mul_cancel_left₀ hd.ne']

lemma select_slope {P : ℝ → Prop} (hP : ∀ᵐ c ∂(volume : Measure ℝ), P c)
    {U V : Set ℝ} (hr : 0 < r) (hl : b-a = r)
    (hu : volume U ≤ ENNReal.ofReal (r/4)) (hv : volume V ≤ ENNReal.ofReal (r/4)) :
    ∃ c ∈ Ioo a b, P c ∧ c ∉ U ∧ c ∉ V := by
  by_contra hn
  have hsub : Ioo a b ≤ᵐ[volume] U ∪ V := by
    filter_upwards [hP] with c hc h
    by_contra h'
    exact hn ⟨c,h,hc,fun e => h' (.inl e),fun e => h' (.inr e)⟩
  have h := (measure_mono_ae hsub).trans ((measure_union_le U V).trans (add_le_add hu hv))
  rw [Real.volume_Ioo,hl,← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal (by positivity)] at he
  linarith

end
end BLBC.Sweep.Fields

