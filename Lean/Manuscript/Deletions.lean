import Manuscript.Realization
import BLBC.Section8.Physical

/-! Page 21. A deterministic refinement with summable expected deletion
counts on increasing squares, for any realization of the centres. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

open BLBC.Manuscript.Coupling
variable {Δ : ℕ}

def cleanWindows (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (q : ℕ → Pt) :=
  ∀ R : ℝ, ∀ᶠ n in atTop, ∀ i ∈ pairs (A n), ‖site (A n) (q n) i‖ ≤ R →
    ¬ (D n).Adj i.1 i.2

theorem discard (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hd : ∀ n, DegBound (A n) (D n) Δ)
    {q : ℕ → Ω → Pt} (hq : ∀ n, MeasurePreserving (q n) (space π) (m : Measure Pt)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ᵐ z ∂space π, cleanWindows (A ∘ j) (D ∘ j) (fun n => q (j n) z) := by
  let F := fun n k => count (A n) (deletions (A n) (D n)) (closedBall 0 (k:ℕ))
  have hf (n k) : Measurable (F n k) := count_meas _ _ measurableSet_closedBall
  have hbound (k : ℕ) : ∀ᶠ n in atTop, (∫⁻ z, F n k (q n z) ∂space π) ≤ err k := by
    have h₀ : Tendsto (fun n => (Δ:ℝ≥0∞) * ((A n).card:ℝ≥0∞)⁻¹ *
        ((volume Q)⁻¹ * volume (closedBall (0:Pt) (k:ℝ)))) atTop (𝓝 0) := by
      have h₁ := ENNReal.Tendsto.const_mul (a := (Δ:ℝ≥0∞))
        (ENNReal.tendsto_inv_nat_nhds_zero.comp hn) (.inr (by finiteness))
      have h₂ : volume (closedBall (0:Pt) (k:ℝ)) ≠ ∞ :=
        (isCompact_closedBall _ _).measure_lt_top.ne
      simpa only [mul_zero,zero_mul,Function.comp_def] using ENNReal.Tendsto.mul_const h₁
        (b := (volume Q)⁻¹ * volume (closedBall (0:Pt) (k:ℝ)))
        (.inr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hv.ne') h₂))
    have hk : 0 < err k := pos_iff_ne_zero.mpr
      (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
    filter_upwards [h₀.eventually_lt_const hk,hn.eventually (eventually_gt_atTop 0)] with n h hn'
    rw [← lintegral_map (hf n k) (hq n).measurable,(hq n).map_eq,hm]
    exact (deleted_moment Q hn' (hd n) measurableSet_closedBall).trans h.le
  obtain ⟨j,hj,h⟩ := Filter.extraction_forall_of_eventually hbound
  let S := fun k => {z | 1 ≤ F (j k) k (q (j k) z)}
  have hb (k) : space π (S k) ≤ err k := by
    have hu := mul_meas_ge_le_lintegral (μ := space π)
      ((hf (j k) k).comp (hq (j k)).measurable) 1
    rw [one_mul] at hu
    exact hu.trans (h k)
  have ht : ∑' k, space π (S k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (f := fun k => space π (S k)) (g := err) hb)
    unfold err
    rw [ENNReal.tsum_geometric_two]
    norm_num
  refine ⟨j,hj,?_⟩
  filter_upwards [ae_eventually_notMem ht] with z hz R
  filter_upwards [hz,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)]
    with k hk hr i hi hdis hdel
  apply hk
  have hpos : 1 ≤ (hits (A (j k)) (deletions (A (j k)) (D (j k)))
      (closedBall 0 (k:ℝ)) (q (j k) z)).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hdel⟩,by
      rw [mem_closedBall,dist_zero_right]; exact hdis.trans hr⟩⟩
  unfold S F count
  simp only [Set.mem_ofPred_eq]
  exact_mod_cast hpos

theorem clear_limit {q : ℕ → Pt} {ω : Process} (hw : cleanWindows A D q)
    (ht : Tendsto (fun n => raw (A n) (D n) (v n) (q n)) atTop (𝓝 ω)) : clear ω := by
  intro g k hk
  obtain ⟨n,hn,hr⟩ := ((hw (1+‖vector g‖)).and (removed_stable ht g k)).exists
  obtain ⟨i,hi⟩ := removed_witness (hr.mpr hk)
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  obtain ⟨hi,hd⟩ := mem_filter.mp hi
  apply hn _ hi _ hd
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left (unit_norm hg) _)

end
end BLBC.Sweep.Local.Manuscript
