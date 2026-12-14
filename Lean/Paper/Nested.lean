import Paper.Endpoints

/-! Page 29. Nested interior intervals with positive mass inside and
on both sides, covering all but a ξ-null set. -/
namespace BLBC.Sweep.Layers.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 750000
open Local Second
variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {ω : Process} {φ : ℕ → ℕ} {ν : Measure Details} [IsFiniteMeasure ν]
  {l r : ℝ}

theorem nested (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1) :
    ∃ u v : ℕ → ℝ, (∀ n, rich ξ (u n) (v n)) ∧
      (∀ i j, i ≤ j → Icc (u i) (v i) ⊆ Icc (u j) (v j)) ∧
      ∀ᵐ x ∂ξ, ∃ n, x ∈ Icc (u n) (v n) := by
  have hc : IsCompact ξ.support := isCompact_Icc.of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed isClosed_Icc hξ)
  have hne := Measure.nonempty_support (show ξ ≠ 0 from NeZero.ne _)
  obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨b,hb,hmax⟩ := hc.exists_isMaxOn hne continuous_id.continuousOn
  have ho : ∀ᵐ x ∂ξ, x ∈ Ioo a b := by
    filter_upwards [Measure.support_mem_ae,away ξ a,away ξ b] with x hx h₁ h₂
    exact ⟨lt_of_le_of_ne (hmin hx) (Ne.symm h₁),lt_of_le_of_ne (hmax hx) h₂⟩
  let d := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Antitone d := fun i j h => one_div_le_one_div_of_le (by positivity)
    (by gcongr)
  have cover (x : ℝ) (hx : x ∈ Ioo a b) : ∀ᶠ n in atTop, x ∈ Ioo (a+d n) (b-d n) := by
    filter_upwards [hd.eventually (gt_mem_nhds (sub_pos.mpr hx.1)),
      hd.eventually (gt_mem_nhds (sub_pos.mpr hx.2))] with n h h'
    exact ⟨by linarith,by linarith⟩
  obtain ⟨x,hx,hx'⟩ := (ho.and Measure.support_mem_ae).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp (cover x hx)
  refine ⟨fun n => a+d (n+N),fun n => b-d (n+N),?_,?_,?_⟩
  · intro n
    have hp : 0 < d (n+N) := by unfold d; positivity
    exact ⟨(Measure.mem_support_iff_forall _).mp ha _
        (isOpen_Iio.mem_nhds (show a < a+d (n+N) by linarith)),
      (Measure.mem_support_iff_forall _).mp hx' _
        (isOpen_Ioo.mem_nhds (hN _ (Nat.le_add_left N n))),
      (Measure.mem_support_iff_forall _).mp hb _
        (isOpen_Ioi.mem_nhds (show b-d (n+N) < b by linarith))⟩
  · intro i j hij
    have hh := hm (Nat.add_le_add_right hij N)
    exact Icc_subset_Icc (by linarith) (by linarith)
  · filter_upwards [ho] with y hy
    obtain ⟨n,hn⟩ := ((tendsto_add_atTop_nat N).eventually (cover y hy)).exists
    exact ⟨n,hn.1.le,hn.2.le⟩

end
end BLBC.Sweep.Layers.Paper
