import BLBC.Section8.Center
import Mathlib.MeasureTheory.Measure.ContinuousPreimage

/-!
# Shifting the uniform sampling region

The estimate is uniform over all Borel events, even those which
depend on the finite configuration and on the stage of the sequence.
-/
namespace BLBC.Sweep.Local
open MeasureTheory Set Topology Filter
open scoped ENNReal symmDiff
noncomputable section

def translated (u : Pt) : C(Pt,Pt) := ⟨fun q => q+u,by fun_prop⟩
def loss (Q : Set Pt) (u : Pt) := (volume Q)⁻¹ * volume ((translated u ⁻¹' Q) ∆ Q)

lemma translated_cont : Continuous translated := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_snd.add continuous_fst

lemma translated_preserves (u : Pt) : MeasurePreserving (translated u) volume volume := by
  let _ : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact measurePreserving_add_right _ _

lemma loss_small {Q : Set Pt} (hc : IsCompact Q) (hv : 0 < volume Q) :
    Tendsto (loss Q) (𝓝 0) (𝓝 0) := by
  have ht := tendsto_measure_symmDiff_preimage_nhds_zero (translated_cont.tendsto 0)
    (.of_forall translated_preserves) (translated_preserves 0) hc.measurableSet.nullMeasurableSet
    hc.measure_lt_top.ne
  have he : translated 0 ⁻¹' Q = Q := by ext; simp [translated]
  rw [he] at ht
  have h := ENNReal.Tendsto.const_mul (a := (volume Q)⁻¹) ht
    (.inr (ENNReal.inv_ne_top.mpr hv.ne'))
  rw [mul_zero] at h
  exact h

lemma lost_mass (Q : Set Pt) (u : Pt) {S : Set Pt} (hs : MeasurableSet S) :
    centers Q S ≤ centers Q (translated u ⁻¹' S) + loss Q u := by
  let _ : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [centers,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,Measure.restrict_apply hs,
    Measure.restrict_apply (hs.preimage (translated u).continuous.measurable),loss,← mul_add,
    ← measure_preimage_add_right volume u (S ∩ Q)]
  apply mul_le_mul_right
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro x hx
  by_cases h : x ∈ Q
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr (mem_symmDiff.mpr (.inl ⟨hx.2,h⟩))

lemma perturb_liminf {a b e : ℕ → ℝ≥0∞} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, a n ≤ b n + e n) : liminf a atTop ≤ liminf b atTop := by
  by_contra! hbad
  obtain ⟨x,hx₀,hx⟩ := exists_between hbad
  obtain ⟨y,hy,hy'⟩ := exists_between hx
  have ht : Tendsto (fun n => x + e n) atTop (𝓝 x) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := x)).add he
  have hh : ∀ᶠ n in atTop, x ≤ b n := by
    filter_upwards [ht.eventually_lt_const hy, eventually_lt_of_lt_liminf hy'] with n hn ha
    by_contra! hlt
    exact hn.not_ge ((ha.le.trans (h n)).trans (add_le_add_left hlt.le _))
  exact hx₀.not_ge (le_liminf_of_le (h := hh))

theorem translated_limit {E : Type} [MeasurableSpace E] [TopologicalSpace E]
    [BorelSpace E] [TopologicalSpace.MetrizableSpace E] {m : ProbabilityMeasure Pt}
    {π : ProbabilityMeasure E} {Q : Set Pt} {u : ℕ → Pt} {F : ℕ → Pt → E}
    (hm : (m : Measure Pt) = centers Q) (hc : IsCompact Q) (hv : 0 < volume Q)
    (hu : Tendsto u atTop (𝓝 0)) (hf : ∀ n, Measurable (F n))
    (ht : Tendsto (fun n => m.map (F n)) atTop (𝓝 π)) :
    Tendsto (fun n => m.map ((F n) ∘ translated (u n))) atTop (𝓝 π) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro U hU
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hU).trans
    (perturb_liminf ((loss_small hc hv).comp hu) ?_)
  intro n
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (hf n) hU.measurableSet,
    Measure.map_apply ((hf n).comp (translated _).continuous.measurable) hU.measurableSet,hm]
  exact lost_mass Q (u n) (hU.measurableSet.preimage (hf n))

end
end BLBC.Sweep.Local
