import BLBC.Section8.Plane

/-!
# Lemma 8.1 for the actual second sweep

The conditional mean is stated in integral form with arbitrary
nonnegative joint tests. Almost every realization is approximated
by actual finite processes with no deleted pairs on bounded sets
eventually. The pointwise subsequence is chosen only after the
mean has been identified on the common law.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Second ProbabilityTheory

def Realized (Q : Set Pt) (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (v : ℕ → Pt → Pt)
    (ω : Process) : Prop :=
  ∃ (j : ℕ → ℕ) (q : ℕ → Pt), Tendsto j atTop atTop ∧ (∀ n, q n ∈ Q) ∧
    Tendsto (fun n => raw (A (j n)) (D (j n)) (v (j n)) (q n)) atTop (𝓝 ω) ∧
    Tendsto q atTop (𝓝 ω.1) ∧
    (∀ F : Marked → ℝ, Continuous F → HasCompactSupport F →
      Tendsto (fun n => ∑ i ∈ pairs (A (j n)),
        F (physical (A (j n)) (D (j n)) (v (j n)) (q n) i)) atTop
        (𝓝 (∫ z, F z ∂counting ω))) ∧
    (∀ i : Test, ∀ K : Set Pt, IsCompact K →
      TendstoUniformlyOn (fun n => (signals (A (j n)) (q n) i).val)
        (ω.2.2 i).val atTop K) ∧
    ∀ R : ℝ, ∀ᶠ n in atTop,
      (hits (A (j n)) (pairs (A (j n))) (closedBall 0 R) (q n)).card ≤
        ∑ h ∈ box R, size ω h ∧
      ∀ i ∈ pairs (A (j n)), ‖site (A (j n)) (q n) i‖ ≤ R →
        ¬ (D (j n)).Adj i.1 i.2

variable {L Δ : ℕ} {Q : Set Pt} {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt}
  {v : ℕ → Pt → Pt} {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {μ : ProbabilityMeasure Label}

theorem lemma_8_1 (hc : IsCompact Q) (hv : 0 < volume Q) (hconv : Convex ℝ Q)
    (hsub : Q ⊆ linear ξ '' domain) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ p ∈ A n, p ∈ square)
    (hl : ∀ n, LineBound (A n) L) (hd : ∀ n, DegBound (A n) (D n) Δ)
    (hj : (ξ.prod unitVolume) ⊗ₘ κ = (μ : Measure Label))
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (hu : Tendsto (fun n => empiricalPairs (A n) (v n)) atTop (𝓝 (fullLimit ξ μ))) :
    ∃ (m : ProbabilityMeasure Pt) (π : ProbabilityMeasure Process) (φ : ℕ → ℕ),
      (m : Measure Pt) = centers Q ∧ StrictMono φ ∧
      Tendsto (fun n => law m (A (φ n)) (D (φ n)) (v (φ n))) atTop (𝓝 π) ∧
      π.map Prod.fst = m ∧
      (∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process)) ∧
      IsFiniteMeasure (average π) ∧ average π = target Q (pairLaw ξ κ) ∧
      (∀ F : View → ℝ≥0∞, Measurable F →
        (∫⁻ ω, ∫⁻ x, F (readView ω x) ∂counting ω ∂(π : Measure Process)) =
          ∫⁻ q, mean ξ κ (spatialIntegral F) q ∂centers Q) ∧
      ∀ᵐ ω ∂(π : Measure Process), ω.1 ∈ Q ∧ validLists ω ∧ clear ω ∧
        properMarks ξ ω ∧ IsLocallyFiniteMeasure (counting ω) ∧ Realized Q A D v ω := by
  obtain ⟨m,π,φ,hm,hφ,ht,he,hst,hr⟩ := local_limit hc hv hn hs hd v
  have hf : (μ : Measure Label).fst = ξ.prod unitVolume := by rw [← hj,Measure.fst_compProd]
  have ha := average_eq (A := A ∘ φ) (D := D ∘ φ) (v := v ∘ φ) hm hc.measurableSet hv
    (hn.comp hφ.tendsto_atTop) (fun n => hx (φ n)) (fun n => hs (φ n)) (fun n => hl (φ n))
    hf hξ (hu.comp hφ.tendsto_atTop) (null_boundary hj hξ hc.isClosed hconv hsub) ht
  have hp : average π = target Q (pairLaw ξ κ) := by
    rw [ha]
    change target Q (push ξ (μ : Measure Label)) = _
    unfold target
    rw [law_restrict hj hξ hc.measurableSet hsub]
  have hval : ∀ᵐ ω ∂(π : Measure Process), validLists ω := hr.mono fun _ h => h.2.1
  refine ⟨m,π,φ,hm,hφ,ht,he,hst,?_,hp,fun _ h => intensity hst hval hp hc.measurableSet h,?_⟩
  · rw [ha]
    exact target_finite hv _
  filter_upwards [hr,every_mark hf hξ ha hst hval] with ω h hω
  exact ⟨h.1,h.2.1,h.2.2.1,hω,h.2.2.2⟩

end
end BLBC.Sweep.Local

