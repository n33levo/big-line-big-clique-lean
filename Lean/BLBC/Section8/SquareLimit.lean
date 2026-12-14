import BLBC.Section8.Batch
import BLBC.Section8.Dense

/-!
# Joint convergence on rational lattice squares and of all pointed signals
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Spatial

def squareSample (ω : Process) (d : ℕ) (g : Grid) (n : ℕ) :=
  batch ω (width d n • g) (width d n)

def OnSquares (ω : Process) (φ : ℕ → ℕ) (ν : Measure Details) :=
  ∀ (d : ℕ) (g : Grid) (f : C(Details,ℝ)),
    Tendsto (fun k => ∫ x, f x ∂(squareSample ω d g (φ k) : Measure Details)) atTop
      (𝓝 (∫ x, f x ∂ν))

def OnCompacts (ω : Process) (φ : ℕ → ℕ) (G : Test → Pt) :=
  ∀ (i : Test) (K : Set Pt), IsCompact K →
    TendstoUniformlyOn (fun k => blow i ω (φ k).factorial) (evalGrad (G i)) atTop K

variable {π : ProbabilityMeasure Process} [IsFiniteMeasure (average π)]
  (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))


end
end BLBC.Sweep.Local
