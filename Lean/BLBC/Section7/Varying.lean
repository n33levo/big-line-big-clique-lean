import BLBC.Section7.Unique
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Weak convergence under varying maps

Only a joint continuity condition at almost every limiting label is
needed. The maps at the individual finite stages may be discontinuous.
-/
namespace BLBC.Sweep.Second
open MeasureTheory Filter Topology Set BoundedContinuousFunction
noncomputable section

variable {E F : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
  {μ : ProbabilityMeasure E} {ν : ℕ → ProbabilityMeasure E} {g : E → F} {f : ℕ → E → F}

theorem varying_map (ht : Tendsto ν atTop (𝓝 μ)) (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (h : ∀ᵐ x ∂(μ : Measure E), Tendsto (fun z : ℕ × E => f z.1 z.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (g x))) :
    Tendsto (fun n => (ν n).map (f n)) atTop (𝓝 (μ.map g)) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro U hu
  let V := fun n : ℕ => interior {x | ∀ m ≥ n, f m x ∈ U}
  have hV : Monotone V := fun _ _ hle =>
    interior_mono fun _ hx m hm => hx m (hle.trans hm)
  have hsub : g ⁻¹' U ≤ᵐ[(μ : Measure E)] ⋃ n, V n := by
    filter_upwards [h] with x hx hu'
    obtain ⟨P,hP,Q,hQ,he⟩ := eventually_prod_iff.mp (hx.eventually (hu.mem_nhds hu'))
    obtain ⟨n,hn⟩ := eventually_atTop.mp hP
    exact mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr
      (hQ.mono fun _ ha m hm => he (hn m hm) ha)⟩
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hg hu.measurableSet]
  apply le_trans (measure_mono_ae hsub)
  rw [hV.measure_iUnion]
  refine iSup_le fun n => (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht
    (show IsOpen (V n) from isOpen_interior)).trans (liminf_le_liminf ?_)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (hf m) hu.measurableSet]
  exact measure_mono fun _ hx => (interior_subset hx) m hm

theorem varying_integral (ht : Tendsto ν atTop (𝓝 μ)) (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (h : ∀ᵐ x ∂(μ : Measure E), Tendsto (fun z : ℕ × E => f z.1 z.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (g x))) (w : F →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, w (f n x) ∂(ν n : Measure E)) atTop
      (𝓝 (∫ x, w (g x) ∂(μ : Measure E))) := by
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (varying_map ht hf hg h) w
  simp only [ProbabilityMeasure.toMeasure_map,
    integral_map (hg.aemeasurable) w.continuous.aestronglyMeasurable,
    integral_map (hf _).aemeasurable w.continuous.aestronglyMeasurable] at hlim
  exact hlim

theorem product_limit [SecondCountableTopology E] (ht : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (fun n => (ν n).prod (ν n)) atTop (𝓝 (μ.prod μ)) :=
  (ProbabilityMeasure.continuous_prod.tendsto (μ,μ)).comp (ht.prodMk_nhds ht)

end
end BLBC.Sweep.Second
