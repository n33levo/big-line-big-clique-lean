import Manuscript.Observers

/-! §10.2. For every real translation the full joint law of all marked
observations and recentered potentials is invariant, with centre fixed.
Finite observations are included by extending any list by zero. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}


def readProcess (F : ℕ → ProbeTest) (h : Pt) (ω : Process) : Observation :=
  (ω.1,moved h ω.2.2,fun i => ∫ z, (F i).f (z.1-h,z.2) ∂counting ω)

lemma read_eq {ω : Process} (hw : validLists ω) (F : ℕ → ProbeTest) (h : Pt) :
    readProcess F h ω = tests F h 0 ω := by
  unfold readProcess tests
  simp only [add_zero,evaluate_eq _ hw]
  rfl


end
end BLBC.Sweep.Local.Manuscript
