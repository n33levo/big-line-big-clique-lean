import BLBC.Section10.Closure

/-!
# The transverse law contradicts the normalized joint limit
-/
namespace BLBC.Sweep.Fields
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Layers Second ProbabilityTheory

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {f : Pt → Pt}

theorem projective_joint (hx : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (hf : Measurable f) (ha : AffineLaw ξ κ f) :
    ∃ M, ∀ᵐ z ∂(ξ.prod unitVolume) ⊗ₘ κ, z.2 = asField M z.1 := by
  obtain ⟨hw,hc⟩ := deterministic hx hf ha
  obtain ⟨M,hm⟩ := global_field (velocity_meas κ) hc
  have hfst : ((ξ.prod unitVolume) ⊗ₘ κ).map Prod.fst = ξ.prod unitVolume :=
    Measure.fst_compProd _ _
  rw [← hfst] at hm
  refine ⟨M,?_⟩
  filter_upwards [hw,ae_of_ae_map measurable_fst.aemeasurable hm] with z hz h
  exact hz.trans h

theorem motion_contradiction {t L Δ : ℕ} (hp : Pred t) (hu : UnboundedAdmissible L t Δ) :
    False := by
  obtain ⟨ξ,κ,f,hξ,hd,hx,hκ,hf,ha,hexcl⟩ := proposition_9_1 hp hu
  obtain ⟨M,hM⟩ := projective_joint hx hf ha
  exact hexcl M hM

end
end BLBC.Sweep.Fields

