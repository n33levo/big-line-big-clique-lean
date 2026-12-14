import BLBC.Section8.InvariantGradient

/-!
# Lemma 8.3 for the same process and common averaging scales
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Second ProbabilityTheory

variable {L t Δ B : ℕ} {Q : Set Pt} {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt}
  {v : ℕ → Pt → Pt} {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {μ : ProbabilityMeasure Label} {δ : ℝ}

def gradients (ξ : Measure ℝ) (i : Test) := inverse ξ (lineMoment ξ (test i))

theorem lemma_8_3 (hc : IsCompact Q) (hv : 0 < volume Q) (hconv : Convex ℝ Q)
    (hsub : Q ⊆ linear ξ '' domain) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ p ∈ A n, p ∈ square)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hd : 0 < δ) (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ polygon (A n))
    (hj : (ξ.prod unitVolume) ⊗ₘ κ = (μ : Measure Label))
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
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
  obtain ⟨m,π,ψ,hm,hψ,ht,he,hst,hf,havg,hint,hw⟩ :=
    lemma_8_1 hc hv hconv hsub hn hx hs hl (fun n => (ha n).2.1) hj hξ hu
  have hr : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ properMarks ξ ω ∧ Realized Q A D v ω := by
    filter_upwards [hw] with ω h
    exact ⟨h.2.1,h.2.2.2.1,h.2.2.2.2.2⟩
  obtain ⟨G,φ,hφ,_,hcol⟩ := component_columns hm hv hx hs hn hB hb ha hd hin hξ hψ ht hst hr
  have hform : ∀ᵐ ω ∂(π : Measure Process), GapForm (componentPairs π ω) := by
    filter_upwards [hcol,hr] with ω h hω
    obtain ⟨hfin,_,hu',ho,hG,_,_,_,hrect,hnull,htyp,x,z,y,hc'⟩ := h
    obtain ⟨l,hcomp⟩ := comparable_lines hx hs hl hn hd hin hω.2.2 hφ hu' hG x z y
    change GapForm (pairCount (component π ω))
    exact ⟨_,_,baseLaw_finite _ _ _ _,baseLaw_diffuse _ _ _ _,factor_pos hc',
      component_product hrect ho htyp hc' hcomp⟩
  have hgap : ∀ᵐ ω ∂(π : Measure Process), (∫⁻ p, positiveGap p ∂componentPairs π ω) = 1 := by
    filter_upwards [hcol] with ω h
    exact gap_one h.2.2.2.1 h.2.2.2.2.2.2.2.1
  have heq := same_product (b := intensityScale ξ) (componentPairs_meas π) ENNReal.ofReal_ne_top
    (mean_pair_law hm hc.measurableSet hξ havg) hform hgap
  refine ⟨π,φ,hφ,?_,hst,hf,havg,hint,?_⟩
  · rw [← hm,← he]
    rfl
  filter_upwards [hw,hcol,heq] with ω h h' hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  obtain ⟨hfin,hplane,hcomp,_,hG,_⟩ := h'
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,hfin,hplane,hp,?_,fun i => affine_displacement hξ (test i).continuous⟩
  have eq : (fun i => G i ω) = gradients ξ := by
    funext i
    change pairCount (component π ω) = _ at hp
    rw [hG,vectorIntegral_eq,hp]
    exact invariant_gradient hξ (test i).continuous
  rwa [← eq]

end
end BLBC.Sweep.Local

