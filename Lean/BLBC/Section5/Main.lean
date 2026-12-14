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

/-- Sections 4 and 5 starting with the induction hypothesis and unbounded
admissible sets. The subsequence is absorbed into the output sequence, so
the same labels, motions, positions, and conditional laws remain available
for the normalization argument. -/
theorem first_limit {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedAdmissible L t Δ)
    {ι : Type} [Countable ι] (f : ι → ℝ →ᵇ ℝ) (K : ι → ℝ≥0)
    (hf : ∀ i, LipschitzOnWith (K i) (f i) (Set.Icc 0 1)) :
    ∃ (B : ℕ) (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (w : ℕ → Pt → Pt)
      (μ : FiniteMeasure PairMark) (τ : FiniteMeasure TripleMark) (F : ι → C(Pt,ℝ)),
      0 < B ∧ ThmBound L t Δ B ∧
      (∀ n, Admissible L t Δ (A n) (D n)) ∧
      (∀ n, IsMotion (A n) (w n) ∧ ¬ IsProjectiveOn (A n) (w n)) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      Tendsto (fun n => M (A n)) atTop (𝓝 μ) ∧
      Tendsto (fun n => H (A n)) atTop (𝓝 (τ.map ends)) ∧
      Tendsto (fun n => T (A n)) atTop (𝓝 τ) ∧
      (μ.map ranks : Measure Pt) = volume.restrict triangle ∧
      Splits (μ : Measure PairMark) (pairAt μ) ∧ Splits (τ : Measure TripleMark) (sliceAt (τ : Measure TripleMark)) ∧
      (∀ i, LipschitzWith (‖f i‖₊ + 2*K i) (F i)) ∧
      (∀ i, ∀ S : Set Pt, IsCompact S → S ⊆ Ω →
        TendstoUniformlyOn (fun n => potential (A n) (f i)) (F i) atTop S) ∧
      ∀ᵐ q ∂area,
        (∀ᵐ p ∂pairAt μ q, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1) ∧
        (∫ p, p.2 - p.1 ∂pairAt μ q) = 1 ∧
        (∀ᵐ p ∂sliceAt (τ : Measure TripleMark) q, TripleOrder p) ∧
        (sliceAt (τ : Measure TripleMark) q).map outerRanks ≤ pairAt μ q ∧
        pairAt μ q ≤ (B:ℝ≥0) • (sliceAt (τ : Measure TripleMark) q).map outerRanks ∧
        (sliceAt (τ : Measure TripleMark) q).map leftRanks ≤ (L:ℝ≥0) • pairAt μ q ∧
        (sliceAt (τ : Measure TripleMark) q).map rightRanks ≤ (L:ℝ≥0) • pairAt μ q ∧
        (∀ i, DifferentiableAt ℝ (F i) q ∧
          partials (F i) q = vectorIntegral (derivative (pairAt μ q)) (f i)) ∧
        Rectangles (pairAt μ q) ∧
        (exterior (derivative (pairAt μ q))).restrict {p | p.1 < p.2} =
          (pairAt μ q).toSignedMeasure ∧
        NullSingletonClass (pairAt μ q).fst ∧ NullSingletonClass (pairAt μ q).snd ∧
        NullSingletonClass (rankDerivative (pairAt μ q)).variation ∧
        NoAtoms (rankDerivative (pairAt μ q)).variation := by
  obtain ⟨b,hb⟩ := hp L Δ
  have hB : ThmBound L t Δ (b+1) :=
    fun P G hc => hb P G (Nat.le_trans (Nat.le_succ _) hc)
  obtain ⟨A,D,w,μ,η,τ,ha,hw,hn,hm,hh,ht,rfl,hle,hlo,hadj,hr,_,harea,_,_,hac⟩ :=
    first_sweep hB (Nat.succ_pos _) hu
  have hL : ∀ n, LineBound (A n) L := fun n => (ha n).1
  obtain ⟨ψ,F,hψ,hF,hl,hd⟩ := lemma_5_1 hn hL hm f K hf
  have hφ := hψ.tendsto_atTop
  refine ⟨b+1,A ∘ ψ,D ∘ ψ,w ∘ ψ,μ,τ,F,Nat.succ_pos _,hB,fun n => ha (ψ n),
    fun n => hw (ψ n),hn.comp hφ,hm.comp hφ,hh.comp hφ,ht.comp hφ,hr,
    pairAt_splits (ordered_ae hr) harea,sliceAt_splits (ρ := (τ : Measure TripleMark)) hac,
    hF,hl,?_⟩
  filter_upwards [conditional_projections hr harea hle hlo hadj,hd,
    lemma_5_2 hn hL hm hle hlo hadj] with q hq hdet hdiff
  obtain ⟨ho,hgap,ht',hsub,h0,h1,h2⟩ := hq
  exact ⟨ho,hgap,ht',hsub,h0,h1,h2,hdet.1,hdet.2.1,hdet.2.2,hdiff⟩

end
end BLBC.Sweep
