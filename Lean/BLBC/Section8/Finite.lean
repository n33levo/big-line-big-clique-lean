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


end
end BLBC.Sweep.Local
