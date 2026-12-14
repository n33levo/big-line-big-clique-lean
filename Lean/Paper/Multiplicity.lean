import Manuscript.Deletions
import Manuscript.Stationary

/-! Pages 19–20. Integer masses, with multiplicities, and finite support
on compacts. A null boundary gives eventual equality of counts. -/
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

variable {ω : Process} {r₀ : ℝ} {s : Set Marked}


lemma integer_mass (hw : validLists ω) (hs : s ⊆ spatial r₀) :
    ∃ n : ℕ, counting ω s = n := by
  refine ⟨∑ g ∈ box r₀, ∑ k ∈ Finset.range (size ω g),
    if atSlot ω g k ∈ s then 1 else 0,?_⟩
  rw [count_on hw _ hs]
  simp [Measure.dirac_apply,Set.indicator]

def locations (ω : Process) (r₀ : ℝ) : Set Marked :=
  ⋃ g ∈ box r₀, atSlot ω g '' (↑(Finset.range (size ω g)) : Set ℕ)


end
end BLBC.Sweep.Local.Paper
