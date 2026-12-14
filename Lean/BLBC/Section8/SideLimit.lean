import BLBC.Section8.Adjacent

/-!
# Conditional adjacent-pair inequalities in the local limit
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


open BoundedContinuousFunction

variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {L : ℕ} {Q : Set Pt} {π : ProbabilityMeasure Process} {ω : Process}


lemma component_ae {p : Process → Prop} (h : ∀ᵐ ω ∂(π : Measure Process), p ω) :
    ∀ᵐ ω ∂(π : Measure Process), ∀ᵐ y ∂environment π ω, p y :=
  Measure.ae_ae_of_ae_bind (environment_meas π).aemeasurable (by rwa [environment_total])


end
end BLBC.Sweep.Local
