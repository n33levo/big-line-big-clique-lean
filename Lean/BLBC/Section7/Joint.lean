import BLBC.Section7.Tight

/-!
# A joint limit that cannot be a projective velocity field
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set Finset Matrix Classical
open scoped ENNReal
noncomputable section

def residualTube (M : Mat) := {z : Pt × Pt | ‖z.2 - asField M z.1‖ < 1}

lemma field_cont (M : Mat) : Continuous (asField M) := by
  change Continuous (fun p => affineVelocity p (M *ᵥ hom p))
  simp [affineVelocity,hom,mulVec,dotProduct,Fin.sum_univ_three]
  constructor <;> fun_prop


lemma joint_fst {P : Finset Pt} (hn : 0 < P.card) (w : Pt → Pt) :
    (joint P w).map Prod.fst = empirical P id := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro U hu
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_fst hu,
    joint,empirical_apply (card_pos.mp hn) (measurable_fst hu),empirical_apply (card_pos.mp hn) hu]
  rfl

variable {A : ℕ → Finset Pt} {w : ℕ → Pt → Pt} {μ : ProbabilityMeasure (Pt × Pt)}
  {ν : ProbabilityMeasure Pt} {B L : ℕ}

theorem joint_position (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hs : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν))
    (ht : Tendsto (fun n => joint (A n) (w n)) atTop (𝓝 μ)) :
    (μ : Measure (Pt × Pt)).fst = (ν : Measure Pt) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht continuous_fst
  have h' : Tendsto (fun n => empirical (A n) id) atTop (𝓝 (μ.map Prod.fst)) :=
    h.congr' ((hn.eventually (eventually_gt_atTop 0)).mono fun _ hne => joint_fst hne _)
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h' hs)


end
end BLBC.Sweep
