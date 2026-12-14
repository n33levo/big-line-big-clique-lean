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


lemma translated_preserves (u : Pt) : MeasurePreserving (translated u) volume volume := by
  let _ : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact measurePreserving_add_right _ _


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


end
end BLBC.Sweep.Local
