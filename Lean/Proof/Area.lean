import Paper.Display.Estimates

/-! Page 8. The error in the area test is controlled by the Euclidean
bound (5.2) for every point of each tile. -/
namespace BLBC.Sweep.AsWritten
open Classical Finset MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 850000
variable {P : Finset Pt} {L : ℕ}

lemma plane_distance (x y : Pt) : dist x y ≤ ‖Manuscript.Euclidean.E (x-y)‖ := by
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  constructor <;> apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp <;>
    rw [sq_abs,Manuscript.Euclidean.norm_sq,Prod.fst_sub,Prod.snd_sub] <;>
    linarith [sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]

lemma test_error (hn : 2 ≤ P.card) (hL : LineBound P L) (f : Pt →ᵇ ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hosc : ∀ x ∈ square, ∀ y ∈ square,
      dist x y ≤ Real.sqrt 2 * L / (P.card:ℝ) → dist (f x) (f y) ≤ ε) :
    dist (∫ x in zonogon P, f x) (∫ x, areaTest f x ∂(M P)) ≤ ε := by
  rw [integral_tiles hn _ f.continuous,test_sum,Real.dist_eq,← sum_sub_distrib]
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ pairs P, ε * volume.real (tile P p.1 p.2) := by
      refine sum_le_sum fun p hp => ?_
      have hK := tile_compact hp
      rw [← integral_sub (f.continuous.continuousOn.integrableOn_compact hK)
        (integrableOn_const hK.measure_lt_top.ne),← Real.norm_eq_abs]
      apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
      intro x hx
      have hq : x ∈ square := zonogon_subset P ((tiling hn x).mpr ⟨_,_,hx⟩)
      have hb := base_mem P p.1 p.2
      rw [← dist_eq_norm]
      exact hosc _ hq _ ⟨⟨hb.1.1,hb.2.1⟩,hb.1.2,hb.2.2⟩
        ((plane_distance _ _).trans (equation_5_2 hL hx))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right hε (mass_areas hn)

lemma test_limit {A : ℕ → Finset Pt} (hL : ∀ n, LineBound (A n) L)
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (f : Pt →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, areaTest f x ∂(M (A n))) atTop (𝓝 (∫ x in Ω, f x)) := by
  apply (integral_zonogon hn f).congr_dist
  have hlim : Tendsto (fun n => Real.sqrt 2 * L / ((A n).card:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hf⟩ := Metric.uniformContinuousOn_iff.mp
    (square_compact.uniformContinuousOn_of_continuous f.continuous.continuousOn) (ε/2) (by positivity)
  filter_upwards [hn.eventually (eventually_ge_atTop 2),hlim.eventually_lt_const hδ] with n hcard hδ'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact (AsWritten.test_error hcard (hL n) f (half_pos hε).le
    (fun x hx y hy he => (hf x hx y hy (he.trans_lt hδ')).le)).trans_lt (half_lt_self hε)



end
end BLBC.Sweep.AsWritten
