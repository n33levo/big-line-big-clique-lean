import Proof.Averages
import Proof.Final

/-! The simultaneous assertions in Lemma 11.1 with all three measures. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1700000



open BLBC.Sweep.Local.Paper

theorem lemma_11_1 {π : ProbabilityMeasure Process} [IsFiniteMeasure (average π)] {ξ : Measure ℝ}
    (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))
    (hτ : ∀ g, MeasurePreserving (τ g) (canonicalLaw π) (canonicalLaw π))
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ properMarks ξ ω) :
    Visible.MeanTests π ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂(π : Measure Process), IsFiniteMeasure (component π ω) ∧
        ScaledThree ω φ (component π ω) ∧ OnCompacts ω φ (fun i => Visible.G π i (Visible.read ω)) := by
  obtain ⟨hM,φ,hφ,h⟩ := Submitted.BLBC.Sweep.Local.AsWritten.joint_averages ht hτ hw
  refine ⟨hM,φ,hφ,?_⟩
  filter_upwards [h] with ω hω
  exact ⟨hω.1,hω.2.1,hω.2.2.2⟩

#print axioms lemma_11_1

end
end BLBC.Sweep.Local.AsWritten
