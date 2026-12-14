import BLBC.Section9.Domain

/-!
# Proposition 9.1 from the second sweep and the induction hypotheses
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

open ProbabilityTheory

theorem proposition_9_1 {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedAdmissible L t Δ) :
    ∃ (ξ : Measure ℝ) (κ : VelocityKernel) (f : Pt → Pt),
      IsProbabilityMeasure ξ ∧ NullSingletonClass ξ ∧ (∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) ∧
      IsMarkovKernel κ ∧ Measurable f ∧ AffineLaw ξ κ f ∧
      ∀ M, ¬ (∀ᵐ z ∂(ξ.prod unitVolume) ⊗ₘ κ, z.2 = asField M z.1) := by
  obtain ⟨B,A,D,w,ξ,ν,μ,hb,hB,ha,hw,hn,hs,hi,hξ,hd,hm,he,ht,_,_,hj,_,hg,hpos,_,hl,hQ⟩ :=
    second_sweep hp hu
  let κ := (μ : Measure Label).condKernel
  refine ⟨ξ,κ,coefficients ξ κ,hξ,hd,hm,inferInstance,coefficients_meas ξ κ,?_,?_⟩
  · apply affine_law hpos
    intro Q hc hv hconv hsub
    obtain ⟨δ,hδ,_,hin⟩ := (hQ Q hc hconv hsub).1
    obtain ⟨π,φ,hφ,hc',_,_,havg,_,hω⟩ :=
      lemma_8_3 hc hv hconv hsub hn hi hs hB hb ha hδ hin hj hm hl
    have hh := good_component (π := π) (ξ := ξ) (by
      filter_upwards [hω] with ω h
      exact ⟨h.2.1,h.2.2.2.1⟩)
    apply fits_on_region hm hc' hc havg
    filter_upwards [hω,hh] with ω h ho
    obtain ⟨hq,hval,_,hproper,_,hr,hfin,hplane,hpair,hcomp,_⟩ := h
    obtain ⟨s⟩ := scene_exists hp hB ha (fun n => (hw n).1) hi hs hn hm he ht hδ hin
      hsub hq hr hval hproper hφ hcomp
    exact ⟨hpair,component_line s hplane hpair ho⟩
  · unfold κ
    rw [hj]
    exact hg

end
end BLBC.Sweep.Layers

