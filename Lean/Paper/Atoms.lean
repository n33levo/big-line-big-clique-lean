import Submission.Atoms
import BLBC.Section5.Main

/-! Both invocations of the general Lemma 6.2 use the nonzero pair
measure obtained from the gap integral. -/
namespace BLBC.Sweep.Paper
open MeasureTheory Filter Topology Finset BoundedContinuousFunction
open scoped NNReal
noncomputable section

theorem atom_law {P : Measure Pt} [IsFiniteMeasure P] {T : Measure Triple} [IsFiniteMeasure T]
    {B L : ℝ≥0} (hgap : (∫ p, p.2 - p.1 ∂P) = 1) (hr : Rectangles P)
    (ho : ∀ᵐ p ∂P, p.1 < p.2) (ht : ∀ᵐ t ∂T, TripleOrder t)
    (h0 : P ≤ B • T.map outerRanks) (h1 : T.map leftRanks ≤ L • P)
    (h2 : T.map rightRanks ≤ L • P) :
    NullSingletonClass P.fst ∧ NullSingletonClass P.snd ∧
    NullSingletonClass (rankDerivative P).variation ∧ NoAtoms (rankDerivative P).variation := by
  have hne : P ≠ 0 := by intro he; simp [he] at hgap
  have h₁ := no_first_atom hr.planar ho ht h0 h1 h2
  have h₂ := no_second_atom hr.planar ho ht h0 h1 h2
  have hρ := BLBC.Submission.lemma_6_2 (rankDerivative P) P hne T B L hr ho ht h0 h1 h2
  exact ⟨h₁,h₂,variation_diffuse,hρ⟩

theorem ranks_diffuse {A : ℕ → Finset Pt} {μ : FiniteMeasure PairMark} {τ : FiniteMeasure TripleMark}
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
  obtain ⟨ho,hgap,ht,_,h0,h1,h2⟩ := hq
  exact atom_law hgap hr (ho.mono fun _ h => h.2.1) ht h0 h1 h2

end
end BLBC.Sweep.Paper
