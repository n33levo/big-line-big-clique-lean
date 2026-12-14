import Proof.Check
import Proof.Breakpoints

/-! The common test index represents precisely the functions D of §6.1.
Check their values in both weighted prefixes and at every scale of §10,
and state Lemma 11.1 with a quantifier over those functions. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1700000


open RationalPL (PaperTest)
open BLBC.Sweep.Local.Paper

lemma tests_exact (f : ℝ → ℝ) :
    PaperTest f ↔ ∃ i : Test, EqOn f (test i) (Set.Icc 0 1) :=
  RationalPL.family_exact f

lemma weighted_agree {P : Finset Pt} (c : Pt → ℝ) (r : Pt → ℝ)
    (hr : ∀ x ∈ P, r x ∈ Set.Icc (0:ℝ) 1) (f : ℝ → ℝ) (i : Test)
    (he : EqOn f (test i) (Set.Icc 0 1)) :
    weighted P c (f ∘ r) = weighted P c (test i ∘ r) := by
  unfold weighted
  exact congrArg (fun z : ℝ => z / P.card) (sum_congr rfl fun x hx =>
    congrArg (fun y => c x * y) (he (hr x hx)))

theorem same_prefixes {f : ℝ → ℝ} (hf : PaperTest f) :
    ∃ i : Test, EqOn f (test i) (Set.Icc 0 1) ∧
      (∀ P : Finset Pt, potential P f = potential P (test i)) ∧
      (∀ P : Finset Pt, (∀ p ∈ P, p ∈ square) → Second.potential P f = Second.potential P (test i)) ∧
      ∀ P : Finset Pt, InjOn Prod.fst (P : Set Pt) → (∀ p ∈ P, p ∈ square) → 2 ≤ P.card →
        ∀ q z, (signals P q i).val z =
          (P.card:ℝ) * (Second.potential P f (nearest P (atOffset P.card q z)) -
            Second.potential P f (nearest P q)) := by
  obtain ⟨i,hi⟩ := (tests_exact f).mp hf
  have h₂ (P : Finset Pt) (hp : ∀ p ∈ P, p ∈ square) :
      Second.potential P f = Second.potential P (test i) := by
    funext x
    exact weighted_agree (P := P) (Second.coefficients P x) Prod.fst
      (fun p h => (hp _ h).1) f i hi
  refine ⟨i,hi,?_,h₂,?_⟩
  · intro P
    funext x
    exact weighted_agree (P := P) (coefficients P x) (R P)
      (fun p h => ⟨(R_pos h).le,R_le h⟩) f i hi
  intro P hx hp hn q z
  change (P.card:ℝ) * (extension P i (atOffset P.card q z) - extension P i q) = _
  rw [extension_projection P i hx hp hn _,extension_projection P i hx hp hn _,h₂ P hp]

theorem all_paper_tests {π : ProbabilityMeasure Process} [IsFiniteMeasure (average π)]
    {ξ : Measure ℝ}
    (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))
    (hτ : ∀ g, MeasurePreserving (τ g) (canonicalLaw π) (canonicalLaw π))
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ properMarks ξ ω) :
    Visible.MeanTests π ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂(π : Measure Process), IsFiniteMeasure (component π ω) ∧
        ScaledThree ω φ (component π ω) ∧
        ∀ f : ℝ → ℝ, PaperTest f →
          ∃ i : Test, EqOn f (test i) (Set.Icc 0 1) ∧
            (∀ P : Finset Pt, potential P f = potential P (test i)) ∧
            (∀ P : Finset Pt, (∀ p ∈ P, p ∈ square) → Second.potential P f = Second.potential P (test i)) ∧
            ∀ K : Set Pt, IsCompact K →
              TendstoUniformlyOn (fun k => blow i ω (φ k).factorial)
                (evalGrad (Visible.G π i (Visible.read ω))) atTop K := by
  obtain ⟨hc,φ,hφ,h⟩ := lemma_11_1 ht hτ hw
  refine ⟨hc,φ,hφ,?_⟩
  filter_upwards [h] with ω hω
  refine ⟨hω.1,hω.2.1,fun f hf => ?_⟩
  obtain ⟨i,hi,h₁,h₂,_⟩ := same_prefixes hf
  exact ⟨i,hi,h₁,h₂,hω.2.2 i⟩

#print axioms all_paper_tests
#print axioms same_prefixes

end
end BLBC.Sweep.Local.AsWritten
