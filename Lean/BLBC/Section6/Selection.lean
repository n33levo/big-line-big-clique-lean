import BLBC.Section6.Interval

/-!
# Selecting a point, three columns and the diffuse coordinate law
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset BoundedContinuousFunction
open scoped NNReal
noncomputable section

lemma area_ne : NeZero area := by
  have : (volume : Measure Pt).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have hm : ((1/2,1/4) : Pt) ∈ Ω := by norm_num [Ω]
  have hp : 0 < (volume : Measure Pt) Ω := omega_open.measure_pos _ ⟨_,hm⟩
  constructor
  intro he
  apply hp.ne'
  rw [← Measure.restrict_apply_univ]
  exact congrArg (fun m : Measure Pt => m Set.univ) he


end
end BLBC.Sweep
