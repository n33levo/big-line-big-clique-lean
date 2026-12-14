import BLBC.Section8.Stationarity

/-!
# The locally finite marked counting measure

Each occupied entry contributes a Dirac mass, including when two
entries have identical locations or marks. The hidden and blocker
data remain attached to the corresponding pair.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

abbrev Details := CompactMark × CompactMark × Bool × UnitCoord × Bool
abbrev Marked := Pt × Details

def datum (h : Grid) (r : Slot) : Marked := (place h r,r.2.2)
def atSlot (ω : Process) (h : Grid) (k : ℕ) := datum h (ω.2.1 h k)
def contribution (ω : Process) (h : Grid) (k : ℕ) : Measure Marked :=
  if ω ∈ occupied h k then Measure.dirac (atSlot ω h k) else 0
def counting (ω : Process) : Measure Marked :=
  Measure.sum fun h => Measure.sum (contribution ω h)

lemma atSlot_cont (h : Grid) (k : ℕ) : Continuous (fun ω => atSlot ω h k) :=
  ((place_cont h).comp (slot_cont h k)).prodMk (slot_cont h k).snd.snd

lemma contribution_meas (h : Grid) (k : ℕ) : Measurable (fun ω => contribution ω h k) :=
  Measurable.ite (occupied_open h k).measurableSet
    (Measure.measurable_dirac.comp (atSlot_cont h k).measurable) measurable_const

lemma counting_meas : Measurable counting := by
  apply Measure.measurable_of_measurable_coe
  intro S hs
  simp only [counting,Measure.sum_apply _ hs]
  exact Measurable.tsum fun h => Measurable.tsum fun k =>
    (Measure.measurable_coe hs).comp (contribution_meas h k)

variable {ω : Process} {R : ℝ}

def spatial (R : ℝ) := {z : Marked | ‖z.1‖ ≤ R}

lemma count_on (hw : validLists ω) (R : ℝ) {S : Set Marked} (hs : S ⊆ spatial R) :
    counting ω S = ∑ h ∈ box R, ∑ k ∈ Finset.range (size ω h),
      Measure.dirac (atSlot ω h k) S := by
  rw [counting,Measure.sum_apply_of_countable,tsum_eq_sum (s := box R)]
  · refine sum_congr rfl fun h _ => ?_
    rw [Measure.sum_apply_of_countable,tsum_eq_sum (s := Finset.range (size ω h))]
    · exact sum_congr rfl fun k hk => by
        rw [contribution,ite_eq_left ((hw h k).mpr (mem_range.mp hk))]
    · intro k hk
      rw [contribution,ite_eq_right (mt (hw h k).mp (mt mem_range.mpr hk)),FunLike.coe_zero,
        Pi.zero_apply]
  · intro h hh
    rw [Measure.sum_apply_of_countable]
    refine tsum_eq_zero_iff.mpr fun k => ?_
    have hn : atSlot ω h k ∉ S := fun hx => hh (place_mem (hs hx))
    unfold contribution
    split
    · simp [Measure.dirac_apply,hn]
    · rfl

lemma counting_locally_finite (hw : validLists ω) : IsLocallyFiniteMeasure (counting ω) := by
  constructor
  intro z
  refine ⟨spatial (‖z.1‖+1),?_,?_⟩
  · exact (continuous_fst.norm.continuousAt).eventually
      (ge_mem_nhds (lt_add_one ‖z.1‖))
  · rw [count_on hw _ (Subset.refl _)]
    exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.sum_lt_top.mpr fun _ _ => measure_lt_top _ _

lemma lintegral_on (hw : validLists ω) {F : Marked → ℝ≥0∞}
    (hs : ∀ z, R < ‖z.1‖ → F z = 0) :
    (∫⁻ z, F z ∂counting ω) = ∑ h ∈ box R, ∑ k ∈ Finset.range (size ω h), F (atSlot ω h k) := by
  rw [counting,lintegral_sum_measure,tsum_eq_sum (s := box R)]
  · refine sum_congr rfl fun h _ => ?_
    rw [lintegral_sum_measure,tsum_eq_sum (s := Finset.range (size ω h))]
    · exact sum_congr rfl fun k hk => by
        rw [contribution,ite_eq_left ((hw h k).mpr (mem_range.mp hk)),lintegral_dirac]
    · intro k hk
      rw [contribution,ite_eq_right (mt (hw h k).mp (mt mem_range.mpr hk)),lintegral_zero_measure]
  · intro h hh
    rw [lintegral_sum_measure]
    refine tsum_eq_zero_iff.mpr fun k => ?_
    unfold contribution
    split
    · rw [lintegral_dirac]
      exact hs _ (lt_of_not_ge fun he => hh (place_mem he))
    · exact lintegral_zero_measure _

end
end BLBC.Sweep.Local
