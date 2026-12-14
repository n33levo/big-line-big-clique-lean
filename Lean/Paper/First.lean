import Paper.Rank

/-! Lemma 5.2. Pass to the limit on each rank rectangle, then use
step functions in the two ranks. -/
namespace BLBC.Sweep.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 3000
variable {p : ℕ} {r : ℕ × ℕ}

open Manuscript.First
variable {B L t Δ : ℕ}

theorem lemma_5_2 (hB : ThmBound L t Δ B) (hb : 0 < B)
    {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    {μ η : FiniteMeasure PairMark}
    (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 μ))
    (hη : Tendsto (fun n => H (A n)) atTop (𝓝 η)) :
    (μ : Measure PairMark) ≤ (B:ℝ≥0) • (η : Measure PairMark) := by
  apply lipschitz_tests
  intro g K hl hg hg'
  rw [scaled_integral]
  have hu : (η : Measure PairMark) ≤ μ := by
    apply measure_le_tests
    intro f hp _
    exact le_of_tendsto_of_tendsto' (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hη f)
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ f) fun n => H_test (A n) _ hp
  have hs : ∀ᵐ x ∂(μ : Measure PairMark), ranks x ∈ square := by
    filter_upwards [ordered_ae (rank_marginal hn hμ)] with x hx
    exact ⟨⟨hx.1.le,(hx.2.1.trans hx.2.2).le⟩,⟨(hx.1.trans hx.2.1).le,hx.2.2.le⟩⟩
  let G := fun (z : Pt) (x : PairMark) => g (x.1,z)
  have hc (x) : Continuous (fun z => G z x) :=
    g.continuous.comp (continuous_const.prodMk continuous_id)
  have hm (z) : Measurable (G z) :=
    g.continuous.measurable.comp (measurable_fst.prodMk measurable_const)
  refine compare_cells (u := ranks) measurable_snd hs (ae_mono hu hs)
    hm (fun _ _ => ⟨hg _,hg' _⟩) hc B ?_
  intro p hp r _
  apply rank_rect_limit hB hb ha hn hμ hη hu hp r (fun x => g (x,corner p r))
    (fun _ => hg _) (fun _ => hg' _) (K := K)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Prod.dist_eq,max_eq_left dist_nonneg] using hl.dist_le_mul (x,corner p r) (y,corner p r)

end
end BLBC.Sweep.Paper
