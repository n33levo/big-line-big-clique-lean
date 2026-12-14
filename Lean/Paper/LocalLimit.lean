import Paper.Multiplicity
import Paper.Windows
import Paper.Action
import BLBC.Section8.Lemma81

/-! §10.1–2. Conclusions for the same process, centre and realization. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset BLBC.Sweep.Local.Manuscript
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1500000
variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}
  {P J : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {r : ℕ × ℕ}

def OnWindows (Q : Set Pt) (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (v : ℕ → Pt → Pt)
    (ω : Process) : Prop :=
  ∃ (j : ℕ → ℕ) (q : ℕ → Pt), Tendsto j atTop atTop ∧ (∀ n, q n ∈ Q) ∧
    Tendsto (fun n => raw (A (j n)) (D (j n)) (v (j n)) (q n)) atTop (𝓝 ω) ∧
    Tendsto q atTop (𝓝 ω.1) ∧
    (∀ F : Marked → ℝ, Continuous F → HasCompactSupport F →
      Tendsto (fun n => ∑ i ∈ pairs (A (j n)),
        F (physical (A (j n)) (D (j n)) (v (j n)) (q n) i)) atTop
        (𝓝 (∫ z, F z ∂counting ω))) ∧
    (∀ i : Test, ∀ K : Set Pt, IsCompact K →
      TendstoUniformlyOn (fun n => magnified (A (j n)) (q n) i)
        (ω.2.2 i).val atTop K) ∧
    (∀ (s : Set Marked) (r₀ : ℝ), s ⊆ spatial r₀ → counting ω (frontier s) = 0 →
      ∀ᶠ n in atTop, counting (raw (A (j n)) (D (j n)) (v (j n)) (q n)) s = counting ω s) ∧
    ∀ R : ℝ, ∀ᶠ n in atTop,
      (hits (A (j n)) (pairs (A (j n))) (closedBall 0 R) (q n)).card ≤
        ∑ h ∈ box R, size ω h ∧
      ∀ i ∈ pairs (A (j n)), ‖site (A (j n)) (q n) i‖ ≤ R →
        ¬ (D (j n)).Adj i.1 i.2


end
end BLBC.Sweep.Local.Paper
