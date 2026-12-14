import Proof.Hilbert
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Page 21. Truncate an integrable observable at levels n and
use dominated convergence in L¹. -/
namespace BLBC.Sweep.Spatial.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset Function
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem truncate (x : Lp ℝ 1 μ) :
    ∃ y : ℕ → Lp ℝ 2 μ, Tendsto (fun n => toOne (y n)) atTop (𝓝 x) := by
  let u := fun (n : ℕ) => {z | ‖x z‖ ≤ (n:ℝ)}
  have hu (n) : MeasurableSet (u n) :=
    measurableSet_le (Lp.stronglyMeasurable x).measurable.norm measurable_const
  have hu' (n : ℕ) : MemLp ((u n).indicator x) 2 μ := by
    apply MemLp.of_bound ((Lp.stronglyMeasurable x).aestronglyMeasurable.indicator (hu n)) (n:ℝ)
    exact ae_of_all _ fun z => by
      by_cases hz : z ∈ u n
      · rw [indicator_of_mem hz]; exact hz
      · rw [indicator_of_notMem hz,norm_zero]; positivity
  let y := fun n => (hu' n).toLp _
  have he (n : ℕ) : ⇑(toOne (y n)) =ᵐ[μ] (u n).indicator x := (hu' n).coeFn_toLp
  refine ⟨y,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  let F := fun n z => dist ((u n).indicator x z) (x z)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    ((hu' n).aestronglyMeasurable.dist (Lp.stronglyMeasurable x).aestronglyMeasurable)
  have hb (n : ℕ) : ∀ᵐ z ∂μ, ‖F n z‖ ≤ ‖x z‖ := by
    filter_upwards with z
    by_cases hz : z ∈ u n <;> simp [F,hz]
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun n => F n z) atTop (𝓝 (0:ℝ)) := by
    filter_upwards with z
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x z‖)] with n hn
    simp [F,show z ∈ u n from hn]
  have h := tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ))
    (fun z => ‖x z‖) hm (L1.integrable_coeFn x).norm hb hlim
  rw [integral_zero] at h
  apply h.congr
  intro n
  rw [L1.dist_eq_integral_dist]
  exact integral_congr_ae ((he n).mono fun z hz => congrArg (fun a => dist a (x z)) hz.symm)

end
end BLBC.Sweep.Spatial.AsWritten
