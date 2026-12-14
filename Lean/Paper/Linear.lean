import Paper.Distribution

/-! Lemma 11.1, equation (11.3). Every locally uniform sublimit has
the prescribed distributional gradient. The zero value fixes the constant. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset Spatial Manuscript Jacobian.Paper
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 3500
attribute [local instance] Jacobian.Manuscript.haar
variable {π : ProbabilityMeasure Process} {ω : Process} {i : Test} {b : Bool}
  {f : Pt → ℝ} {C : ℝ≥0}
open Jacobian.Paper renaming coord → gradComp

theorem linear_limits (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process)) :
    ∃ (G : Test → Process → Pt) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ i, Measurable (G i)) ∧
      ∀ᵐ ω ∂(π : Measure Process), ∀ i K, IsCompact K →
        TendstoUniformlyOn (fun k => blow i ω (φ k).factorial) (evalGrad (G i ω)) atTop K := by
  obtain ⟨φ,hφ,hw⟩ := squares ht
  refine ⟨Manuscript.G π,φ,hφ,fun i => (gradient_meas _ _ _).prodMk (gradient_meas _ _ _),?_⟩
  filter_upwards [hw] with ω hω i
  let X := fun k => (⟨blow i ω (φ k).factorial,(blow_lip _ _ _).continuous⟩ : C(Pt,ℝ))
  have hx (k) : X k ∈ anchored (bound i) :=
    ⟨blow_lip _ _ _,by simp [X,blow,U_zero]⟩
  suffices Tendsto X atTop (𝓝 (⟨evalGrad (Manuscript.G π i ω),(evalGrad (Manuscript.G π i ω)).continuous⟩ : C(Pt,ℝ))) from
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp this
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨Y,hY,ms,hms,hy⟩ := (anchored_compact _).tendsto_subseq (x := X ∘ ns) (fun j => hx _)
  have hσ := hns.comp hms.tendsto_atTop
  have e : Y = (⟨evalGrad (Manuscript.G π i ω),(evalGrad (Manuscript.G π i ω)).continuous⟩ : C(Pt,ℝ)) := by
    ext x
    apply affine hY.1 hY.2
    intro b a ha
    have h := distribution b (fun k => blow_lip i ω (φ k).factorial)
      (fun d g => hω i d g b) ha
    have hh := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hy
    have h' := weak_star b (fun k => blow_lip i ω (φ (ns (ms k))).factorial) hY.1 hh ha
    have he := tendsto_nhds_unique h' (h.comp hσ)
    cases b <;> exact he
  exact ⟨ms,e ▸ hy⟩

end
end BLBC.Sweep.Local.Paper
