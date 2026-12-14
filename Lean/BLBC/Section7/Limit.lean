import BLBC.Section7.Joint

/-!
# Equation (16) and exclusion of all projective graphs
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set
open scoped ProbabilityTheory
noncomputable section

theorem joint_limit {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedAdmissible L t Δ) :
    ∃ (B : ℕ) (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (w : ℕ → Pt → Pt)
      (ξ : Measure ℝ) (ν : ProbabilityMeasure Pt) (μ : ProbabilityMeasure (Pt × Pt)),
      0 < B ∧ ThmBound L t Δ B ∧
      (∀ n, Admissible L t Δ (A n) (D n)) ∧
      (∀ n, IsMotion (A n) (w n) ∧ Quantile (A n) (w n) (cutoff B L (A n).card)) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      (∀ n, ∀ p ∈ A n, p ∈ square) ∧ (∀ n, InjOn Prod.fst (A n : Set Pt)) ∧
      IsProbabilityMeasure ξ ∧ NullSingletonClass ξ ∧ (∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) ∧
      (ν : Measure Pt) = ξ.prod unitVolume ∧
      Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν) ∧
      Tendsto (fun n => joint (A n) (w n)) atTop (𝓝 μ) ∧
      (μ : Measure (Pt × Pt)).fst = ξ.prod unitVolume ∧
      (ξ.prod unitVolume) ⊗ₘ (μ : Measure (Pt × Pt)).condKernel = (μ : Measure (Pt × Pt)) ∧
      (∀ M, (μ : Measure (Pt × Pt)) (residualTube M) < 1) ∧
      ∀ M, ¬ (∀ᵐ z ∂(μ : Measure (Pt × Pt)), z.2 = asField M z.1) := by
  obtain ⟨B,A,D,w,ξ,ν,hb,hB,ha,hw,hn,hq,hi,hξ,hd,hm,he,ht⟩ := normalized_sequence hp hu
  obtain ⟨μ,φ,hφ,hμ⟩ := joint_subsequence (lemma_7_1 hB hb ha hw hn hq he ht).2
  have hφ' := hφ.tendsto_atTop
  have hn' : Tendsto (fun n => (A (φ n)).card) atTop atTop := hn.comp hφ'
  have hs : Tendsto (fun n => empirical (A (φ n)) id) atTop (𝓝 ν) := ht.comp hφ'
  have hf := (joint_position hn' hs hμ).trans he
  have hv (n) := (hw (φ n)).2
  refine ⟨B,A ∘ φ,D ∘ φ,w ∘ φ,ξ,ν,μ,hb,hB,fun n => ha _,fun n => hw _,hn',fun n => hq _,
    fun n => hi _,hξ,hd,hm,he,hs,hμ,hf,?_,limit_tube hb hn' hv hμ,no_projective_limit hb hn' hv hμ⟩
  rw [← hf,Measure.disintegrate]

end
end BLBC.Sweep
