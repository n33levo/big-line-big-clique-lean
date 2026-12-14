import BLBC.Section9.Coefficients
import Submission.Field
import Manuscript.Targets

/-! The conditional affine law of (12.1) and a point-mass criterion. -/
namespace BLBC.Manuscript
open MeasureTheory ProbabilityTheory Filter Topology Set Classical Matrix
open Sweep Sweep.Second Sweep.Layers Sweep.Fields
noncomputable section

def Eq121 (ξ : Measure ℝ) (κ : VelocityKernel) : Prop :=
  ∀ᵐ p ∂(volume.restrict domain), ∃ α β : ℝ, ∀ᵐ z ∂Λ ξ κ p,
    z.2.2 - p.2 * z.2.1 = α + β*z.1

lemma dirac_of_constant {m : Measure Pt} [IsProbabilityMeasure m] {p : Pt}
    (h : ∀ᵐ z ∂m, z = p) : m = Measure.dirac p := by
  have he : m.map id = m.map (fun _ => p) := Measure.map_congr h
  simpa using he

end
end BLBC.Manuscript
