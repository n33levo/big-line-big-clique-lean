import BLBC.Section8.ZoomCoordinates

/-!
# The determinant formula, atom exclusion and three typical positions
# in the invariant component
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {ω : Process} {Q : Set Pt} {δ : ℝ} {G : Test → Pt}
  {φ : ℕ → ℕ} {ν : Measure Details} [IsFiniteMeasure ν] {L B : ℕ}

theorem local_formulas (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hl : ∀ n, LineBound (A n) L)
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hd : 0 < δ)
    (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ Second.polygon (A n))
    (hw : validLists ω) (hr : Realized Q A D v ω) (hφ : StrictMono φ)
    (hc : OnCompacts ω φ G) (ha : OnPlane ω φ ν) (hp : ∀ᵐ p ∂pairCount ν, orderedEnds p)
    (hh : pairCount ν ≤ (B:ℝ≥0) • hiddenCount ν)
    (hadj : ∀ b, (tripleCount ν).map (branch b) ≤ (L:ℝ≥0) • pairCount ν) :
    let P := pairCount ν
    (∀ i, G i = vectorIntegral (derivative P) (test i)) ∧
      (∀ i j, bracket P (test i) (test j) = det2 (G i) (G j)) ∧
      (∀ b, G (axis b) = if b then (0,1) else (1,0)) ∧
      (∫ p, p.2 - p.1 ∂P) = 1 ∧ Rectangles P ∧
      (exterior (derivative P)).restrict {p | p.1 < p.2} = P.toSignedMeasure ∧
      NullSingletonClass P.fst ∧ NullSingletonClass P.snd ∧
      NullSingletonClass (rho P) ∧ NoAtoms (rho P) ∧
      (∀ᵐ x ∂rho P, Typical P x) ∧ ∃ x z y, ColumnRanks P x z y := by
  have h := local_bracket hx hs hl hn hd hin hw hr hφ hc ha
  have he := axis_grad hc (coordinates_local hx hs hn hd hin hr)
  have hgap := gap_moment hp h he
  have hm := identify_moments (κ := pairCount ν) probe G he h
  have hrect := identify_rectangles (κ := pairCount ν) probe G he h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := local_atom_exclusion hp hh hadj hrect
  have h₅ := tripleCount_order hp hadj
  have ho : ∀ᵐ p ∂pairCount ν, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 := hp
  have houter := triple_outer ν
  have hle := houter.le.trans (hidden_le ν)
  rw [← houter] at hh
  exact ⟨fun i => by rw [vectorIntegral_eq]; exact (hm i).symm,
    h,he,hgap,hrect,exterior_restrict hrect ho,h₁,h₂,h₃,h₄,typical_ae hrect ho,
    choose_columns hrect ho hgap h₅ hle hh (hadj true) (hadj false)⟩

variable {m : ProbabilityMeasure Pt} {π : ProbabilityMeasure Process}
  [IsFiniteMeasure (average π)] {ξ : Measure ℝ} {t Δ : ℕ} {ψ : ℕ → ℕ}


end
end BLBC.Sweep.Local
