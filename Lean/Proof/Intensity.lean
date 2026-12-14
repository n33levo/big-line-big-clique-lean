import Proof.Squares
import Proof.Lower
import Proof.Moment
import Proof.Cuts
import Proof.Ten
import Paper.Formulas

/-! Pages 21–24. The conditional pair law, the two limits of the
separated box statistic, projective coordinates and the second moment. -/
namespace BLBC.Sweep.Local.AsWritten
open BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset BLBC.Sweep.Local.Manuscript
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1500000
variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}
  {P J : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {r : ℕ × ℕ}
open BLBC.Sweep.Manuscript.First
open BLBC.Sweep.Paper
open BLBC.Sweep.Paper renaming rect → rankBox
variable {f g : C(Ends,ℝ)}

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]

variable [IsFiniteMeasure (average π)] {δ : ℝ} {ψ : ℕ → ℕ}

theorem component_columns
    (hmean : (π : Measure Process).bind (componentPairs π) = gapProduct ξ (intensityScale ξ)) (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ x ∈ A n, x ∈ square)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hd : 0 < δ) (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ Second.polygon (A n))
    (hξ : ∀ᵐ y ∂ξ, y ∈ Set.Icc (0:ℝ) 1) (hψ : StrictMono ψ)
    (hl : Tendsto (fun n => law m (A (ψ n)) (D (ψ n)) (v (ψ n))) atTop (𝓝 π))
    (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))
    (hτ : ∀ g, MeasurePreserving (τ g) (canonicalLaw π) (canonicalLaw π))
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ properMarks ξ ω ∧ Joint L Q A D v ω) :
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
  have ha' := hw.mono fun _ h => And.intro h.1 h.2.2.1
  obtain ⟨_,φ,hφ,hc⟩ := AsWritten.joint_averages ht hτ hw'
  let G := fun i => Visible.G π i ∘ Visible.read
  have hG : ∀ i, Measurable (G i) := fun i => (Visible.G_meas π i).comp Visible.measurable_read
  have hh := AsWritten.lemma_11_2 (A := A ∘ ψ) (D := D ∘ ψ) (v := v ∘ ψ)
    (pairCount_order hξ hw') hmean ht hm hv (fun _ => hx _) (fun _ => hs _) (hn.comp hψ.tendsto_atTop)
    hB hb (fun _ => ha _) hl hφ (by
      filter_upwards [hw,hc] with ω hw hc
      exact ⟨hw.1,hc.1,hc.2.2.1⟩)
  have hL : ∀ n, LineBound (A n) L := fun n => (ha n).1
  refine ⟨G,φ,hφ,hG,?_⟩
  filter_upwards [hc,hh,ha',pairCount_order hξ hw',AsWritten.side_limit (hw.mono fun _ h => h.2.2.2.1)] with ω hc' hh' hr hp hadj
  obtain ⟨hf,_,hplane,hcomp⟩ := hc'
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_,_,_,h₆,_,h₇,h₈⟩ :=
    local_formulas hx hs hL hn hd hin hr.1 hr.2 hφ hcomp hplane hp hh' hadj
  exact ⟨hf,hplane,hcomp,hp,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩


open Second ProbabilityTheory
variable {κ : VelocityKernel} [IsMarkovKernel κ] {μ : ProbabilityMeasure Label}

theorem intensities {L t Δ B : ℕ} {Q : Set Pt} {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt}
  {v : ℕ → Pt → Pt} {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {μ : ProbabilityMeasure Label} {δ : ℝ}
    (hc : IsCompact Q) (hv : 0 < volume Q) (hconv : Convex ℝ Q)
    (hsub : Q ⊆ linear ξ '' domain) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ p ∈ A n, p ∈ square)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hd : 0 < δ) (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ polygon (A n))
    (hj : (ξ.prod unitVolume) ⊗ₘ κ = (μ : Measure Label))
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    {ν : ProbabilityMeasure Pt} (hν : (ν : Measure Pt) = ξ.prod unitVolume)
    (hpos : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν))
    (hu : Tendsto (fun n => empiricalPairs (A n) (v n)) atTop (𝓝 (fullLimit ξ μ))) :
    ∃ (π : ProbabilityMeasure Process) (φ : ℕ → ℕ),
      StrictMono φ ∧ (π : Measure Process).map Prod.fst = centers Q ∧
      (∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process)) ∧
      IsFiniteMeasure (Local.average π) ∧ Local.average π = target Q (pairLaw ξ κ) ∧
      (∀ F : View → ℝ≥0∞, Measurable F →
        (∫⁻ ω, ∫⁻ x, F (readView ω x) ∂counting ω ∂(π : Measure Process)) =
          ∫⁻ q, mean ξ κ (spatialIntegral F) q ∂centers Q) ∧
      ∀ᵐ ω ∂(π : Measure Process), ω.1 ∈ Q ∧ validLists ω ∧ clear ω ∧ properMarks ξ ω ∧
        IsLocallyFiniteMeasure (counting ω) ∧ Realized Q A D v ω ∧
        IsFiniteMeasure (component π ω) ∧ OnPlane ω φ (component π ω) ∧
        pairCount (component π ω) = gapProduct ξ (intensityScale ξ) ∧
        OnCompacts ω φ (gradients ξ) ∧
        ∀ i h, evalGrad (gradients ξ i) (linear ξ h) = ∫ x, test i x * line h x ∂ξ := by
  have hl : ∀ n, LineBound (A n) L := fun n => (ha n).1
  obtain ⟨m,π,ψ,hm,hψ,ht,he,hst,hτ,hf,havg,hint,hw⟩ :=
    AsWritten.lemma_10_1 hc hv hconv hsub hn hx hs hl (fun n => (ha n).2.1) hj hξ hν hpos hu
  have hr : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ properMarks ξ ω ∧ Joint L Q A D v ω := by
    filter_upwards [hw] with ω h
    exact ⟨h.2.1,h.2.2.2.1,h.2.2.2.2.2⟩
  have hmean := Layers.Paper.restricted_mean hc.measurableSet havg hξ MeasurableSet.univ
  rw [preimage_univ,Measure.restrict_univ,← hm,measure_univ,one_smul] at hmean
  obtain ⟨G,φ,hφ,_,hcol⟩ := AsWritten.component_columns
    hmean hm hv hx hs hn hB hb ha hd hin hξ hψ ht hst hτ hr
  have hform : ∀ᵐ ω ∂(π : Measure Process), GapForm (componentPairs π ω) := by
    filter_upwards [hcol,hr] with ω h hω
    obtain ⟨hfin,_,hu',ho,hG,_,_,_,hrect,hnull,htyp,x,z,y,hc'⟩ := h
    obtain ⟨l,hcomp⟩ := AsWritten.comparable_lines hx hs hl hn hd hin hω.2.2.1 hφ hu' hG x z y
    change GapForm (pairCount (component π ω))
    exact ⟨_,_,baseLaw_finite _ _ _ _,baseLaw_diffuse _ _ _ _,factor_pos hc',
      component_product hrect ho htyp hc' hcomp⟩
  have hi : ∀ᵐ ω ∂(π : Measure Process), Identified (componentPairs π ω) := by
    filter_upwards [hcol,hform] with ω h hf
    exact identify h.2.2.2.1 hf h.2.2.2.2.2.2.2.1
  have heq := component_identity hc hv havg hξ hi
  refine ⟨π,φ,hφ,?_,hst,hf,havg,hint,?_⟩
  · rw [← hm,← he]
    rfl
  filter_upwards [hw,hcol,heq] with ω h h' hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  obtain ⟨hfin,hplane,hcomp,_,hG,_⟩ := h'
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆.1,hfin,hplane,hp,?_,fun i => affine_displacement hξ (test i).continuous⟩
  have eq : (fun i => G i ω) = gradients ξ := by
    funext i
    change pairCount (component π ω) = _ at hp
    rw [hG,vectorIntegral_eq,hp]
    exact invariant_gradient hξ (test i).continuous
  rwa [← eq]

end
end BLBC.Sweep.Local.AsWritten
