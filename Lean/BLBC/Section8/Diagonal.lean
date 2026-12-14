import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# One deterministic subsequence for countably many observables
-/
namespace BLBC.Sweep.Spatial
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 550000

variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [Countable ι] {f : ι → ℕ → Ω → ℝ} {g : ι → Ω → ℝ}

lemma diagonal (h : ∀ i, TendstoInMeasure μ (f i) atTop (g i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => f i (φ n) ω) atTop (𝓝 (g i ω)) := by
  cases isEmpty_or_nonempty ι with
  | inl he => exact ⟨id,strictMono_id,ae_of_all _ (fun _ i => isEmptyElim i)⟩
  | inr he =>
    obtain ⟨u,hu⟩ := exists_surjective_nat ι
    let r := fun k : ℕ => (2:ℝ≥0∞)⁻¹ ^ k
    let bad := fun (i : ι) (k n : ℕ) => {ω | r k ≤ edist (f i n ω) (g i ω)}
    have hr (k) : 0 < r k := by
      unfold r
      rw [← ENNReal.inv_pow]
      exact ENNReal.inv_pos.mpr (by finiteness)
    have hm (k : ℕ) : ∃ n ≥ k, ∀ j ∈ Finset.range k, μ (bad (u j) k n) ≤ r k := by
      refine ((eventually_ge_atTop k).and ((eventually_all_finset (Finset.range k)).mpr
        (fun j _ => ?_))).exists
      exact (h (u j) (r k) (hr k)).eventually (ge_mem_nhds (hr k))
    choose a ha hb using hm
    obtain ⟨φ,hφ,hψ⟩ := strictMono_subseq_of_id_le ha
    refine ⟨a ∘ φ,hψ,ae_all_iff.mpr ?_⟩
    intro i
    obtain ⟨j,rfl⟩ := hu i
    let S := fun k => if j < k then bad (u j) k (a k) else ∅
    have hs : (∑' k, μ (S k)) ≠ ∞ := by
      have he (k) : μ (S k) ≤ r k := by
        by_cases h' : j < k
        · rw [show S k = _ from ite_eq_left h']
          exact hb k j (mem_range.mpr h')
        simp [S,h']
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum he)
      simp [r,ENNReal.tsum_geometric,ENNReal.one_sub_inv_two]
    filter_upwards [ae_eventually_notMem hs] with ω hω
    suffices Tendsto (fun n => f (u j) (a n) ω) atTop (𝓝 (g (u j) ω)) from
      this.comp hφ.tendsto_atTop
    apply EMetric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨m,hm'⟩ := ENNReal.exists_inv_two_pow_lt hε.ne'
    filter_upwards [hω,eventually_gt_atTop j,eventually_ge_atTop m] with k hw hk hk'
    have hl : edist (f (u j) (a k) ω) (g (u j) ω) < r k := by
      simpa only [S,ite_eq_left hk,bad,mem_ofPred_eq,not_le] using hw
    refine hl.trans_le (le_trans ?_ hm'.le)
    unfold r
    rw [← ENNReal.inv_pow,← ENNReal.inv_pow,ENNReal.inv_le_inv]
    exact pow_le_pow_right₀ (by norm_num) hk'

end
end BLBC.Sweep.Spatial

