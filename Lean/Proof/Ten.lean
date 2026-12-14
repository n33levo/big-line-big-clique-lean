import Proof.Joint
import Proof.Limit
import Proof.Tails

/-! Page 20, Lemma 10.1. The actual microscopic potentials use nearest
projection. Recover the compact representation for the ergodic estimates. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset BLBC.Sweep.Local.Manuscript
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1500000
variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}
  {P J : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {r : ℕ × ℕ}

open Second ProbabilityTheory BLBC.Sweep.Local.Paper

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {μ : ProbabilityMeasure Label}

theorem lemma_10_1 (hc : IsCompact Q) (hv : 0 < volume Q) (hconv : Convex ℝ Q)
    (hsub : Q ⊆ linear ξ '' domain) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ p ∈ A n, p ∈ square)
    (hl : ∀ n, LineBound (A n) L) (hd : ∀ n, DegBound (A n) (D n) Δ)
    (hj : (ξ.prod unitVolume) ⊗ₘ κ = (μ : Measure Label))
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    {ν : ProbabilityMeasure Pt} (hν : (ν : Measure Pt) = ξ.prod unitVolume)
    (hpos : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν))
    (hu : Tendsto (fun n => empiricalPairs (A n) (v n)) atTop (𝓝 (fullLimit ξ μ))) :
    ∃ (m : ProbabilityMeasure Pt) (π : ProbabilityMeasure Process) (φ : ℕ → ℕ),
      (m : Measure Pt) = centers Q ∧ StrictMono φ ∧
      Tendsto (fun n => law m (A (φ n)) (D (φ n)) (v (φ n))) atTop (𝓝 π) ∧
      π.map Prod.fst = m ∧
      (∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process)) ∧
      (∀ h, MeasurePreserving (τ h) (canonicalLaw π) (canonicalLaw π)) ∧
      IsFiniteMeasure (average π) ∧ average π = target Q (pairLaw ξ κ) ∧
      (∀ F : View → ℝ≥0∞, Measurable F →
        (∫⁻ ω, ∫⁻ x, F (readView ω x) ∂counting ω ∂(π : Measure Process)) =
          ∫⁻ q, mean ξ κ (spatialIntegral F) q ∂centers Q) ∧
      ∀ᵐ ω ∂(π : Measure Process), ω.1 ∈ Q ∧ validLists ω ∧ clear ω ∧
        properMarks ξ ω ∧ IsLocallyFiniteMeasure (counting ω) ∧ Joint L Q A D v ω := by
  obtain ⟨m,π,φ,hm,hφ,ht,he,hst,hτ,_,hr⟩ :=
    AsWritten.canonical_limit hc hv hconv hn hs hd hx v
  have hf : (μ : Measure Label).fst = ξ.prod unitVolume := by rw [← hj,Measure.fst_compProd]
  have ha := AsWritten.average_eq (A := A ∘ φ) (D := D ∘ φ) (v := v ∘ φ) hm hc.measurableSet hν (hpos.comp hφ.tendsto_atTop) hv
    (hn.comp hφ.tendsto_atTop) (fun n => hx (φ n)) (fun n => hs (φ n)) (fun n => hl (φ n))
    (hu.comp hφ.tendsto_atTop) (null_boundary hj hξ hc.isClosed hconv hsub) ht
    (hr.mono fun ω h g => ⟨size ω g,fun he => (lt_irrefl _) ((h.2.1 g _).mp he)⟩)
  have hp : average π = target Q (pairLaw ξ κ) := by
    rw [ha]
    change target Q (push ξ (μ : Measure Label)) = _
    unfold target
    rw [law_restrict hj hξ hc.measurableSet hsub]
  have hval : ∀ᵐ ω ∂(π : Measure Process), validLists ω := hr.mono fun _ h => h.2.1
  refine ⟨m,π,φ,hm,hφ,ht,he,hst,hτ,?_,hp,fun _ h => intensity hst hval hp hc.measurableSet h,?_⟩
  · rw [ha]
    exact target_finite hv _
  filter_upwards [hr,every_mark hf hξ ha hst hval] with ω h hω
  exact ⟨h.1,h.2.1,h.2.2.1,hω,h.2.2.2.1,joint hs hl hξ h.2.1 hω
    (AsWritten.recovered hx hs hn h.2.2.2.2.1)⟩

end
end BLBC.Sweep.Local.AsWritten
