import BLBC.Section8.Counting

/-!
# Vague convergence of the counting measures
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

variable {ω : Process} {R : ℝ} {F : Marked → ℝ}

lemma integral_on (hw : validLists ω) (hi : Integrable F (counting ω))
    (hs : ∀ z, R < ‖z.1‖ → F z = 0) :
    (∫ z, F z ∂counting ω) = ∑ h ∈ box R, ∑ k ∈ Finset.range (size ω h), F (atSlot ω h k) := by
  have hj (h : Grid) : Integrable F (Measure.sum (contribution ω h)) :=
    hi.mono_measure (Measure.le_sum (fun i => Measure.sum (contribution ω i)) h)
  unfold counting at hi ⊢
  rw [integral_sum_measure hi, tsum_eq_sum (s := box R)]
  · refine sum_congr rfl fun h _ => ?_
    rw [integral_sum_measure (hj h),tsum_eq_sum (s := Finset.range (size ω h))]
    · exact sum_congr rfl fun k hk => by
        rw [contribution,ite_eq_left ((hw h k).mpr (mem_range.mp hk)),integral_dirac]
    · intro k hk
      rw [contribution,ite_eq_right (mt (hw h k).mp (mt mem_range.mpr hk)),integral_zero_measure]
  · intro h hh
    rw [integral_sum_measure (hj h)]
    have he (k : ℕ) : (∫ z, F z ∂contribution ω h k) = 0 := by
      unfold contribution
      split
      · rw [integral_dirac]
        exact hs _ (lt_of_not_ge fun he => hh (place_mem he))
      · exact integral_zero_measure _
    simp only [he,tsum_zero]

lemma size_raw (P : Finset Pt) (D : SimpleGraph Pt) (w : Pt → Pt) (q : Pt) (h : Grid) :
    size (raw P D w q) h = (cluster P h q).card := by
  have he : ∃ k, raw P D w q ∉ occupied h k :=
    ⟨_,fun h => (lt_irrefl _ (occupied_iff.mp h))⟩
  rw [size,dite_eq_left he]
  exact le_antisymm (Nat.find_min' he (mt occupied_iff.mp (lt_irrefl _)))
    (le_of_not_gt (mt occupied_iff.mpr (Nat.find_spec he)))

lemma valid_raw (P : Finset Pt) (D : SimpleGraph Pt) (w : Pt → Pt) (q : Pt) :
    validLists (raw P D w q) := fun _ _ => by rw [size_raw,occupied_iff]

lemma spatial_bound (hs : HasCompactSupport F) : ∃ R, ∀ z, R < ‖z.1‖ → F z = 0 := by
  obtain ⟨R,hR⟩ := hs.isCompact.exists_bound_of_continuousOn continuous_fst.continuousOn
  exact ⟨R,fun z hz => by
    by_contra h
    exact hz.not_ge (hR z (subset_tsupport F h))⟩

lemma integral_box (hw : validLists ω) (hf : Continuous F)
    (hs : HasCompactSupport F) (hR : ∀ z, R < ‖z.1‖ → F z = 0) :
    (∫ z, F z ∂counting ω) = ∑ h ∈ box R, ∑ k ∈ Finset.range (size ω h), F (atSlot ω h k) := by
  have := counting_locally_finite hw
  exact integral_on hw (hf.integrable_of_hasCompactSupport hs) hR

variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {q : ℕ → Pt}

theorem vague (ht : Tendsto (fun n => raw (A n) (D n) (v n) (q n)) atTop (𝓝 ω))
    (hw : finiteLists ω) (hf : Continuous F) (hs : HasCompactSupport F) :
    Tendsto (fun n => ∫ z, F z ∂counting (raw (A n) (D n) (v n) (q n))) atTop
      (𝓝 (∫ z, F z ∂counting ω)) := by
  obtain ⟨R,hR⟩ := spatial_bound hs
  rw [integral_box (valid_of_limit ht hw) hf hs hR]
  let u := fun n => raw (A n) (D n) (v n) (q n)
  have hh (h : Grid) (k : ℕ) : Tendsto (fun n => F (atSlot (u n) h k)) atTop
      (𝓝 (F (atSlot ω h k))) := ((hf.comp (atSlot_cont h k)).tendsto ω).comp ht
  have hlim := tendsto_finsetSum (box R) fun h _ =>
    tendsto_finsetSum (Finset.range (size ω h)) fun k _ => hh h k
  refine hlim.congr' ?_
  filter_upwards [(eventually_all_finset (box R)).mpr (fun h _ => size_stable ht hw h)]
    with n hn
  rw [integral_box (valid_raw _ _ _ _) hf hs hR]
  exact sum_congr rfl fun h hh => by rw [size_raw,hn h hh]

end
end BLBC.Sweep.Local
