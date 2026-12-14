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

theorem component_columns (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ x ∈ A n, x ∈ square)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hd : 0 < δ) (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ Second.polygon (A n))
    (hξ : ∀ᵐ y ∂ξ, y ∈ Set.Icc (0:ℝ) 1) (hψ : StrictMono ψ)
    (hl : Tendsto (fun n => law m (A (ψ n)) (D (ψ n)) (v (ψ n))) atTop (𝓝 π))
    (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ properMarks ξ ω ∧ Realized Q A D v ω) :
    ∃ (G : Test → Process → Pt) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ i, Measurable (G i)) ∧
      ∀ᵐ ω ∂(π : Measure Process),
        let P := pairCount (component π ω)
        IsFiniteMeasure (component π ω) ∧ OnPlane ω φ (component π ω) ∧
        OnCompacts ω φ (fun i => G i ω) ∧ (∀ᵐ p ∂P, orderedEnds p) ∧
        (∀ i, G i ω = vectorIntegral (derivative P) (test i)) ∧
        (∀ i j, bracket P (test i) (test j) = det2 (G i ω) (G j ω)) ∧
        (∀ b, G (axis b) ω = if b then (0,1) else (1,0)) ∧
        (∫ p, p.2 - p.1 ∂P) = 1 ∧ Rectangles P ∧
        NullSingletonClass (rho P) ∧ (∀ᵐ x ∂rho P, Typical P x) ∧
        ∃ x z y, ColumnRanks P x z y := by
  have hw' := hw.mono fun _ h => And.intro h.1 h.2.1
  have ha' := hw.mono fun _ h => And.intro h.1 h.2.2
  obtain ⟨G,φ,hφ,hG,hc⟩ := spatial_averaging ht hw'
  have hh := lemma_8_2 (A := A ∘ ψ) (D := D ∘ ψ) (v := v ∘ ψ)
    hm hv (fun _ => hx _) (fun _ => hs _) (hn.comp hψ.tendsto_atTop)
    hB hb (fun _ => ha _) hl ht (hw.mono fun _ h => h.1)
  have hL : ∀ n, LineBound (A n) L := fun n => (ha n).1
  refine ⟨G,φ,hφ,hG,?_⟩
  filter_upwards [hc,hh,ha',pairCount_order hξ hw',side_limit hs hL ha'] with ω hc' hh' hr hp hadj
  obtain ⟨hf,_,hplane,hcomp⟩ := hc'
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_,_,_,h₆,_,h₇,h₈⟩ :=
    local_formulas hx hs hL hn hd hin hr.1 hr.2 hφ hcomp hplane hp hh' hadj
  exact ⟨hf,hplane,hcomp,hp,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

end
end BLBC.Sweep.Local

