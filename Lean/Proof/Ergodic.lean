import Proof.Truncate

/-! Page 21. Extend from L² to L¹ by truncation and contractivity. The starting corner may vary arbitrarily. -/
namespace BLBC.Sweep.Spatial.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset Function
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S T : E →ₗᵢ[ℝ] E} {x y : E}

lemma rect_closed (S T : E →ₗᵢ[ℝ] E) :
    IsClosed {x | CauchySeq (fun n => rect S T n x)} := by
  let F := fun i : (ℕ × ℕ) × (ℕ × ℕ) => fun x => dist (rect S T i.1 x) (rect S T i.2 x)
  have h : UniformEquicontinuous F := by
    refine LipschitzWith.uniformEquicontinuous F 2 fun i => ?_
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_dist_dist_le (rect S T i.1 x) (rect S T i.2 x) (rect S T i.1 y) (rect S T i.2 y)).trans
    simpa only [NNReal.coe_one,one_mul,NNReal.coe_ofNat,two_mul] using
      add_le_add ((rect_lip S T i.1).dist_le_mul x y) ((rect_lip S T i.2).dist_le_mul x y)
  simp only [cauchySeq_iff_tendsto_dist_atTop_0]
  exact h.equicontinuous.isClosed_setOfPred_tendsto continuous_const


lemma joint_fixed (hc : Function.Commute S T)
    (hy : Tendsto (fun n => rect S T n x) atTop (𝓝 y)) : S y = y ∧ T y = y := by
  have h (U : E →ₗᵢ[ℝ] E) (hs : Function.Commute U S) (ht : Function.Commute U T)
      (hz : Tendsto (fun n => rect S T n (U x - x)) atTop (𝓝 0)) : U y = y := by
    have e (n : ℕ × ℕ) : rect S T n (U x - x) = U (rect S T n x) - rect S T n x := by
      rw [eq_sub_iff_add_eq,← rect_add,sub_add_cancel,rect,rect,
        commute_avg hs,commute_avg ht]
    have hu := ((U.continuous.tendsto _).comp hy).sub hy
    exact sub_eq_zero.mp (tendsto_nhds_unique hu (hz.congr fun n => e n))
  exact ⟨h S (Function.Commute.refl _) hc (shrink_left hc x),
    h T hc.symm (Function.Commute.refl _) (shrink_right S T x)⟩

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {τ : Site → Ω → Ω} (ht : ∀ g, MeasurePreserving (τ g) μ μ)
  (hz : ∀ x, τ 0 x = x) (ha : ∀ i j x, τ i (τ j x) = τ (i+j) x)


include ha in
lemma high_add (i j : Site) (f : Lp ℝ 2 μ) : pull 2 (ht i) (pull 2 (ht j) f) = pull 2 (ht (i+j)) f := by
  apply Lp.ext
  have h₁ := Lp.coeFn_compMeasurePreserving (pull 2 (ht j) f) (ht i)
  have h₂ := (ht i).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f (ht j))
  have h₃ := Lp.coeFn_compMeasurePreserving f (ht (i+j))
  refine h₁.trans (Filter.EventuallyEq.trans h₂ (Filter.EventuallyEq.trans ?_ h₃.symm))
  exact ae_of_all _ fun x => congrArg f ((ha j i x).trans (by rw [add_comm j]))

include ha in
lemma high_commute (i j : Site) : Function.Commute (pull 2 (ht i)) (pull 2 (ht j)) := by
  intro f
  rw [high_add ht ha,high_add ht ha,add_comm]

include ha in
lemma truncate_extension [IsProbabilityMeasure μ] (x : Lp ℝ 1 μ) :
    ∃ y, Tendsto (fun n => rect (op ht east) (op ht north) n x) atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  obtain ⟨y,hy⟩ := truncate x
  refine (rect_closed (op ht east) (op ht north)).mem_of_tendsto hy (.of_forall fun i => ?_)
  have h := joint_projection (high_commute ht ha east north) (y i)
  have he := (toOne_lip.continuous.continuousAt.tendsto.comp h).cauchySeq
  change CauchySeq (fun n => toOne (rect (pull 2 (ht east)) (pull 2 (ht north)) n (y i))) at he
  simp only [rect,toOne_avg] at he
  exact he

include hz ha in
theorem block_limit [IsProbabilityMeasure μ] (f : Lp ℝ 1 μ) :
    ∃ y : Lp ℝ 1 μ, (∀ i, op ht i y = y) ∧
      ∀ (a b : ℕ → ℕ) (g : ℕ → Site), Tendsto a atTop atTop → Tendsto b atTop atTop →
        Tendsto (fun n => block ht (a n) (b n) (g n) f) atTop (𝓝 y) := by
  obtain ⟨y,hy⟩ := truncate_extension ht ha f
  have h := joint_fixed (op_commute ht ha east north) hy
  have hfix := op_fixed ht hz ha h.1 h.2
  refine ⟨y,hfix,?_⟩
  intro a b g ha' hb'
  have htop : Tendsto (fun n => (a n,b n)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact ha'.prodMk hb'
  rw [tendsto_iff_dist_tendsto_zero]
  refine (tendsto_iff_dist_tendsto_zero.mp (hy.comp htop)).congr' ?_
  filter_upwards with n
  unfold block
  exact ((op ht (g n)).isometry.dist_eq _ y).symm.trans
    (congrArg (dist _) (hfix _))


end
end BLBC.Sweep.Spatial.AsWritten
