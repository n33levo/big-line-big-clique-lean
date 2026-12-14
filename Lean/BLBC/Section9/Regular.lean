import BLBC.Section9.Anchors

/-!
# Supported endpoints in an invariant component
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

variable {π : ProbabilityMeasure Process} {ξ : Measure ℝ} {ν : Measure Details}

def Good (ξ : Measure ℝ) (d : Details) := regular (coreSet ξ) d.1 d.2.1

lemma good_meas (ξ : Measure ℝ) : MeasurableSet {d | Good ξ d} := by
  have hx : Measurable (fun d : Details => (d.1.1:ℝ)) := by fun_prop
  have hy : Measurable (fun d : Details => (d.2.1.1:ℝ)) := by fun_prop
  exact (ordinary_meas.preimage measurable_fst).inter
    ((ordinary_meas.preimage measurable_snd.fst).inter
    (((coreSet_meas ξ).preimage hx).inter
    (((coreSet_meas ξ).preimage hy).inter (measurableSet_lt hx hy))))

lemma good_component (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ properMarks ξ ω) :
    ∀ᵐ ω ∂(π : Measure Process), ∀ᵐ d ∂component π ω, Good ξ d := by
  apply component_support (good_meas ξ)
  filter_upwards [hw] with ω h k hk
  exact (h.2 0 k ((h.1 0 k).mpr hk)).2

lemma good_endpoint {d : Details} (h : Good ξ d) (e : Bool) :
    ordinary (takeMark e d) ∧ near ξ (unpack (takeMark e d)).1 := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h
  cases e
  · exact ⟨h₁,near_of_core h₃⟩
  · exact ⟨h₂,near_of_core h₄⟩

lemma component_nonzero [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hp : pairCount ν = gapProduct ξ (intensityScale ξ)) :
    ν ≠ 0 := by
  intro he
  have h := congrArg symmetric hp
  rw [symmetric_gap] at h
  have hh := congrArg (fun m : Measure Pt => m Set.univ) h
  have hc : 0 < intensityScale ξ := ENNReal.ofReal_pos.mpr (inv_pos.mpr (det_pos hξ))
  simp [he,pairCount,symmetric,divided] at hh
  exact hc.ne' hh.symm

end
end BLBC.Sweep.Layers

