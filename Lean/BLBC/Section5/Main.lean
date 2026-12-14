import BLBC.Section5.Lemma51
import BLBC.Section5.Variation

/-!
# The first limit with its determinant and atom exclusion laws
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset BoundedContinuousFunction
open scoped NNReal
noncomputable section

/-- Lemma 5.2. All the hypotheses here are conclusions of the first sweep. -/
theorem lemma_5_2 {A : ℕ → Finset Pt} {μ : FiniteMeasure PairMark} {τ : FiniteMeasure TripleMark}
    {B L : ℕ} (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hL : ∀ n, LineBound (A n) L) (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 μ))
    (hle : (τ.map ends : Measure PairMark) ≤ μ)
    (hlo : (μ : Measure PairMark) ≤ (B:ℝ≥0) • (τ.map ends : Measure PairMark))
    (hadj : ∀ b, (τ.map (adj b) : Measure PairMark) ≤ (L:ℝ≥0) • (μ : Measure PairMark)) :
    ∀ᵐ q ∂area, NullSingletonClass (pairAt μ q).fst ∧ NullSingletonClass (pairAt μ q).snd ∧
      NullSingletonClass (rankDerivative (pairAt μ q)).variation ∧
      NoAtoms (rankDerivative (pairAt μ q)).variation := by
  have h := conditional_projections (rank_marginal hn hμ) (area_identity hL hn hμ) hle hlo hadj
  filter_upwards [h,rectangles_ae hn hL hμ] with q hq hr
  obtain ⟨ho,_,ht,_,h0,h1,h2⟩ := hq
  exact atom_exclusion hr.planar (ho.mono fun _ h => h.2.1) ht h0 h1 h2


end
end BLBC.Sweep
