import BLBC.Section9.BothSigns
import BLBC.Section9.Regular

/-!
# One affine transverse velocity law in the invariant component
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

variable {ξ : Measure ℝ} {ω : Process} {φ : ℕ → ℕ} {ν : Measure Details}

def Follows (ξ : Measure ℝ) (ω : Process) (a : Pt) (m : CompactMark) :=
  transverseAt ξ ω (unpack m) = lineHeight a m.1

def OnLine (ξ : Measure ℝ) (ω : Process) (ν : Measure Details) :=
  ∃ a, ∀ᵐ d ∂ν, Follows ξ ω a d.1 ∧ Follows ξ ω a d.2.1

theorem component_line [IsProbabilityMeasure ξ] [NullSingletonClass ξ] [IsFiniteMeasure ν]
    (s : Scene ξ ω φ) (ha : OnPlane ω φ ν)
    (hp : pairCount ν = gapProduct ξ (intensityScale ξ)) (hg : ∀ᵐ d ∂ν, Good ξ d) :
    OnLine ξ ω ν := by
  have : NeZero ν := ⟨component_nonzero s.unit_ae hp⟩
  have hs : ∀ᵐ d ∂ν, d ∈ ν.support := Measure.support_mem_ae
  obtain ⟨D,hD,hD'⟩ := (hs.and hg).exists
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hD'
  let u := transverseAt ξ ω (unpack D.1)
  let v := transverseAt ξ ω (unpack D.2.1)
  let a := through D.1.1 D.2.1.1 u v
  refine ⟨a,?_⟩
  filter_upwards [hs,hg] with d hd hd'
  have h (e : Bool) : Follows ξ ω a (takeMark e d) := by
    obtain ⟨hf,hx⟩ := good_endpoint hd' e
    obtain ⟨l,r,hr,hx₁,hx₂,hx₃⟩ := common_interval (near_of_core h₃) (near_of_core h₄) hx h₅
    obtain ⟨z,hz,he⟩ := both_signs (s := s) ha hr
    exact two_anchors hz h₅ (he D hD false h₁ hx₁) (he D hD true h₂ hx₂) (he d hd e hf hx₃)
  exact ⟨h false,h true⟩

end
end BLBC.Sweep.Layers

