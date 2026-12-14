import BLBC.Section8.Ergodic

/-!
# Limits of rectangular averages of commuting isometries
-/
namespace BLBC.Sweep.Spatial
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 550000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S T : E →ₗᵢ[ℝ] E} {x y z : E}

lemma commute_avg (hc : Function.Commute S T) (n : ℕ) (x : E) :
    S (avg T n x) = avg T n (S x) := by
  simp only [avg,birkhoffAverage,birkhoffSum,id_eq,map_smul,map_sum,
    show ∀ i, S (T^[i] x) = T^[i] (S x) from fun i => hc.iterate_right i x]

lemma avg_fixed (h : Tendsto (fun n => avg T n x) atTop (𝓝 y)) : T y = y := by
  have hb : Bornology.IsBounded (Set.range (fun n => id (T^[n] x))) := by
    refine Metric.isBounded_range_iff.mpr ⟨‖x‖+‖x‖,fun i j => ?_⟩
    simpa only [iter_norm,id_eq] using dist_le_norm_add_norm (T^[i] x) (T^[j] x)
  have h₁ := tendsto_birkhoffAverage_apply_sub_birkhoffAverage ℝ (f := T) (g := id) (x := x) hb
  have h₂ : Tendsto (fun n => avg T n (T x)) atTop (𝓝 (T y)) := by
    simp_rw [← commute_avg (Function.Commute.refl ⇑T)]
    exact (T.continuous.tendsto _).comp h
  exact sub_eq_zero.mp (tendsto_nhds_unique (h₂.sub h) h₁)

lemma fixed_avg (hc : Function.Commute S T) (hx : S x = x)
    (h : Tendsto (fun n => avg T n x) atTop (𝓝 y)) : S y = y := by
  have hs := (S.continuous.tendsto y).comp h
  exact tendsto_nhds_unique (hs.congr' (.of_forall fun i => (commute_avg hc i x).trans
    (congrArg (avg T i) hx))) h

lemma rectangular (h₁ : Tendsto (fun n => avg T n x) atTop (𝓝 y))
    (h₂ : Tendsto (fun n => avg S n y) atTop (𝓝 z))
    {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => avg S (a n) (avg T (b n) x)) atTop (𝓝 z) := by
  apply (h₂.comp ha).congr_dist
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff_dist_tendsto_zero.mp (h₁.comp hb)) (fun _ => dist_nonneg)
  intro n
  simpa only [NNReal.coe_one,one_mul,dist_comm y,Function.comp_apply] using!
    (avg_lip S (a n)).dist_le_mul y (avg T (b n) x)

end
end BLBC.Sweep.Spatial

