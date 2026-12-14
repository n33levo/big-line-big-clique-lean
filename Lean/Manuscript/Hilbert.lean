import Manuscript.Strip
import BLBC.Section10.Hilbert

/-! §14, the first three strong derivatives in L² of the abscissas.
Use the bound obtained from three disjoint positive-mass intervals. -/
namespace BLBC.Sweep.Fields.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
noncomputable section
variable {ξ : Measure ℝ} {f w : Pt → Pt} {a : ℝ} {n : ℕ}

theorem ready_ae [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) : ∀ᵐ x ∂ξ, Ready f w x := by
  filter_upwards [hc] with x hx
  refine ⟨hx,fun n => ?_⟩
  obtain ⟨M,hM⟩ := strip_bound hw hc (radius_pos n) (by linarith [radius_small n])
  apply (integrable_indicator_iff (s := Strip (radius n)) measurableSet_Icc).mpr
  exact IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    (hw.comp measurable_prodMk_left).aestronglyMeasurable M
    ((ae_restrict_iff' measurableSet_Icc).mpr (hM x hx))

theorem smoothing_L2 [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) (ha : a ∈ inner n) :
    InL2 ξ n (firstPart w n) (secondPart w n) a :=
  (smooth_respects f w n).in_L2 (ready_ae hw hc) (hc.mono fun _ h => h.1) ha

end
end BLBC.Sweep.Fields.Manuscript
