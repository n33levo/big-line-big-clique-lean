import BLBC.Section8.Conditional

/-!
# From the expected measure to every pair in every integer cell
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Second

def properMarks (ξ : Measure ℝ) (ω : Process) :=
  ∀ h k, ω ∈ occupied h k → offset (ω.2.1 h k) ∈ unitCell ∧
    regular (coreSet ξ) (first (ω.2.1 h k)) (last (ω.2.1 h k))

variable {π : ProbabilityMeasure Process} {S : Set View} {Q : Set Pt} {ξ : Measure ℝ}
  {μ : ProbabilityMeasure Label}

lemma average_full (hs : MeasurableSet S) (he : ∀ᵐ z ∂average π, z ∈ S) :
    ∀ᵐ ω ∂(π : Measure Process), ∀ k < size ω 0, view ω k ∈ S := by
  have hz : average π Sᶜ = 0 := ae_iff.mp he
  rw [average,Measure.bind_apply hs.compl observed_meas.aemeasurable,
    lintegral_eq_zero_iff (show Measurable (fun ω => observed ω Sᶜ) from
      (Measure.measurable_coe hs.compl).comp observed_meas)] at hz
  filter_upwards [hz] with ω h k hk
  change observed ω Sᶜ = 0 at h
  rw [observed,sum_apply] at h
  have h₀ := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => bot_le)).mp h k
    (Finset.mem_range.mpr hk)
  by_contra hn
  simp [hn] at h₀

lemma shift_occupied (ω : Process) (h : Grid) (k : ℕ) :
    shift h ω ∈ occupied 0 k ↔ ω ∈ occupied h k := by
  simp [shift,occupied,shiftRecords]

lemma size_shift (ω : Process) (h : Grid) : size (shift h ω) 0 = size ω h := by
  simp [size,shift_occupied]

lemma view_shift (ω : Process) (h : Grid) (k : ℕ) :
    view (shift h ω) k =
      (ω.1,offset (ω.2.1 h k),first (ω.2.1 h k),last (ω.2.1 h k)) := by
  simp [view,atSlot,datum,place,shift,shiftRecords,vector_zero,first,last]

lemma every_mark [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hj : (μ : Measure Label).fst = ξ.prod unitVolume) (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (ha : average π = target Q (fullLimit ξ μ))
    (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))
    (hv : ∀ᵐ ω ∂(π : Measure Process), validLists ω) :
    ∀ᵐ ω ∂(π : Measure Process), properMarks ξ ω := by
  have hl : ∀ᵐ z ∂average π, legal (coreSet ξ) z := by
    rw [ha]
    exact target_legal hj hξ (coreSet_mem ξ) (coreSet_meas ξ) Q
  have h₀ := average_full (legal_meas (coreSet_meas ξ)) hl
  apply ae_all_iff.mpr
  intro h
  filter_upwards [(ht h).quasiMeasurePreserving.ae h₀,hv] with ω hw hh k hk
  rw [size_shift] at hw
  have he := hw k ((hh h k).mp hk)
  rw [view_shift] at he
  exact he

lemma proper_endpoints {ω : Process} (hw : properMarks ξ ω) {h : Grid} {k : ℕ}
    (hk : ω ∈ occupied h k) :
    let b := first (ω.2.1 h k)
    let c := last (ω.2.1 h k)
    ordinary b ∧ ordinary c ∧ near ξ b.1 ∧ near ξ c.1 ∧ (b.1:ℝ) < c.1 := by
  obtain ⟨_,hb,hc,hx,hy,ho⟩ := hw h k hk
  exact ⟨hb,hc,near_of_core hx,near_of_core hy,ho⟩

end
end BLBC.Sweep.Local

