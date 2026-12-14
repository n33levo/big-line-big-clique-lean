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


end
end BLBC.Sweep.Local
