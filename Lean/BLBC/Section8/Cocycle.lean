import BLBC.Section8.Expectation

/-!
# Linear growth of a stationary additive cocycle

For every direction the ordinary one-dimensional averages converge.
Commuting a fixed translation past the long displacement leaves
a difference bounded in L¹ independently of the displacement.
Consequently every directional limit is invariant under all shifts.
-/
namespace BLBC.Sweep.Spatial
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 550000

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {τ : Site → Ω → Ω} (ht : ∀ g, MeasurePreserving (τ g) μ μ)
  (hz : ∀ x, τ 0 x = x) (ha : ∀ i j x, τ i (τ j x) = τ (i+j) x)

variable {C : Site → Lp ℝ 1 μ}
  (hc : ∀ i j, C (i+j) = C i + op ht i (C j))

include hc in
lemma cocycle_zero : C 0 = 0 := by
  have h := hc 0 0
  rw [add_zero] at h
  have he : op ht 0 (C 0) = 0 := by
    exact add_left_cancel ((h.symm.trans (add_zero _).symm))
  exact (op ht 0).injective (he.trans (map_zero _).symm)

include hz ha hc in
theorem cocycle_average (i : Site) (n : ℕ) :
    avg (op ht i) n (C i) = (n:ℝ)⁻¹ • C (n • i) := by
  have hs : (∑ k ∈ Finset.range n, op ht (k • i) (C i)) = C (n • i) := by
    induction n with
    | zero => simp [cocycle_zero ht hc]
    | succ n ih => rw [sum_range_succ,ih,succ_nsmul,hc]
  simp only [avg,birkhoffAverage,birkhoffSum,id_eq,op_iterate ht hz ha,hs]

include hc in
lemma displacement (i j : Site) : dist (op ht i (C j)) (C j) ≤ ‖C i‖ + ‖C i‖ := by
  have he := hc i j
  rw [add_comm i j,hc] at he
  have h : op ht i (C j) - C j = op ht j (C i) - C i := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact (add_comm _ _).trans (he.symm.trans (add_comm _ _))
  rw [dist_eq_norm,h]
  exact (norm_sub_le _ _).trans (by rw [(op ht j).norm_map])

include hc in
lemma cocycle_fixed (i : Site) {y : Lp ℝ 1 μ}
    (hy : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • C (n • i)) atTop (𝓝 y)) (j : Site) :
    op ht j y = y := by
  have h₁ := ((op ht j).continuous.tendsto y).comp hy
  apply tendsto_nhds_unique h₁
  apply hy.congr_dist
  have h₂ : Tendsto (fun n : ℕ => (‖C j‖+‖C j‖)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
    (fun _ => dist_nonneg) fun n => ?_
  simp only [Function.comp_apply,map_smul,dist_smul₀,norm_inv,Real.norm_natCast,div_eq_inv_mul]
  rw [dist_comm]
  exact mul_le_mul_of_nonneg_left (displacement ht hc j _) (by positivity)

include hz ha hc in
theorem cocycle_limit [IsProbabilityMeasure μ] :
    ∃ G : Site →+ Lp ℝ 1 μ,
      (∀ i j, op ht j (G i) = G i) ∧
      ∀ i, Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • C (n • i)) atTop (𝓝 (G i)) := by
  have hex (i : Site) : ∃ y, Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • C (n • i)) atTop (𝓝 y) := by
    obtain ⟨y,hy⟩ := avg_converges (ht i) (C i)
    exact ⟨y,hy.congr' (.of_forall fun n => cocycle_average ht hz ha hc i n)⟩
  choose G hG using hex
  have hfix (i j : Site) := cocycle_fixed ht hc i (hG i) j
  have hadd (i j : Site) : G (i+j) = G i + G j := by
    have h₁ : Tendsto (fun n : ℕ => op ht (n • i) ((n:ℝ)⁻¹ • C (n • j))) atTop (𝓝 (G j)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine (tendsto_iff_dist_tendsto_zero.mp (hG j)).congr' ?_
      filter_upwards with n
      exact ((op ht (n • i)).isometry.dist_eq _ (G j)).symm.trans (congrArg (dist _) (hfix j _))
    refine tendsto_nhds_unique (hG (i+j)) (((hG i).add h₁).congr' ?_)
    filter_upwards with n
    rw [smul_add,hc,smul_add,map_smul]
  have h₀ : G 0 = 0 := by simpa using (hadd 0 0).symm
  exact ⟨⟨⟨G,h₀⟩,hadd⟩,hfix,hG⟩

end
end BLBC.Sweep.Spatial

