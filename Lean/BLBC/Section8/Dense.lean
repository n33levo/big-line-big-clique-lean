import BLBC.Section8.Component

/-!
# Extending weak convergence from a single countable family
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open TopologicalSpace BoundedContinuousFunction

def checks : ℕ → C(Details,ℝ)
  | 0 => 1
  | n+1 => denseSeq _ n

lemma checks_dense : DenseRange checks :=
  (denseRange_denseSeq _).mono (fun _ hx => by
    obtain ⟨n,rfl⟩ := hx
    exact ⟨n+1,rfl⟩)

lemma integral_lip (ν : Measure Details) [IsFiniteMeasure ν] {C : ℝ≥0}
    (hc : ν.real Set.univ ≤ C) :
    LipschitzWith C (fun f : C(Details,ℝ) => ∫ x, f x ∂ν) := by
  have hi (f : C(Details,ℝ)) : Integrable (⇑f) ν :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm,dist_eq_norm,← integral_sub (hi f) (hi g)]
  apply (norm_integral_le_of_norm_le_const (C := ‖f-g‖) ?_).trans
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  exact ae_of_all _ fun x => (f-g).norm_coe_le_norm x

theorem continuous_tests {ν : ℕ → Measure Details} [∀ n, IsFiniteMeasure (ν n)]
    {μ : Measure Details} [IsFiniteMeasure μ]
    (h : ∀ j, Tendsto (fun n => ∫ x, checks j x ∂ν n) atTop (𝓝 (∫ x, checks j x ∂μ))) :
    ∀ f : C(Details,ℝ), Tendsto (fun n => ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have ht : Tendsto (fun n => (ν n).real Set.univ) atTop (𝓝 (μ.real Set.univ)) := by
    simpa only [checks,ContinuousMap.one_apply,integral_const,smul_eq_mul,mul_one] using h 0
  obtain ⟨B,hB,hb⟩ := ht.cauchySeq.isBounded_range.exists_pos_norm_le
  have he : UniformEquicontinuous (fun n => fun f : C(Details,ℝ) => ∫ x, f x ∂ν n) := by
    apply LipschitzWith.uniformEquicontinuous _ (⟨B,hB.le⟩ : ℝ≥0)
    intro n
    apply integral_lip
    exact (le_abs_self _).trans (hb _ (Set.mem_range_self n))
  have hc := (integral_lip μ (C := ⟨μ.real Set.univ,measureReal_nonneg⟩) le_rfl).continuous
  exact fun f => checks_dense.induction_on f (he.equicontinuous.isClosed_setOfPred_tendsto hc) h

theorem weak_tests {ν : ℕ → FiniteMeasure Details} {μ : FiniteMeasure Details}
    (h : ∀ j, Tendsto (fun n => ∫ x, checks j x ∂(ν n : Measure Details)) atTop
      (𝓝 (∫ x, checks j x ∂(μ : Measure Details)))) :
    Tendsto ν atTop (𝓝 μ) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f =>
    continuous_tests (ν := fun n => (ν n : Measure Details)) (μ := (μ : Measure Details))
      h f.toContinuousMap

end
end BLBC.Sweep.Local

