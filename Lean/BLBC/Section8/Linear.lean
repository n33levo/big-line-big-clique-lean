import BLBC.Section8.Scales

/-!
# Locally uniform linear limits of all blown-down potentials

A compact set lies within distance 1/d of finitely many lattice
nodes of denominator d. The Lipschitz constants do not depend on
the averaging scale.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

variable {π : ProbabilityMeasure Process} {ω : Process} {i : Test} {G : Pt} {a : ℕ → ℕ}

lemma uniform_nodes (hn : ∀ d g, Tendsto (fun k => blow i ω (a k) (node d g)) atTop
    (𝓝 (evalGrad G (node d g)))) {K : Set Pt} (hc : IsCompact K) :
    TendstoUniformlyOn (fun k => blow i ω (a k)) (evalGrad G) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let L := ‖evalGrad G‖₊
  have ht : Tendsto (fun d : ℕ => ((L:ℝ)+bound i) * (denom d:ℝ)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto denom atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
    simp_rw [← div_eq_mul_inv]
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp h)
  obtain ⟨d,hd⟩ := (ht.eventually_lt_const (half_pos hε)).exists
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  let S := box ((denom d:ℝ)*R)
  have he : ∀ᶠ k in atTop, ∀ g ∈ S,
      dist (evalGrad G (node d g)) (blow i ω (a k) (node d g)) < ε/2 := by
    refine (eventually_all_finset _).mpr fun g _ => ?_
    filter_upwards [(Metric.tendsto_nhds.mp (hn d g)) _ (half_pos hε)] with k hk
    exact (dist_comm _ _).trans_lt hk
  filter_upwards [he] with k hk x hx
  let g := grid ((denom d:ℝ) • x)
  have hg : g ∈ S := by
    apply grid_mem
    rw [norm_smul,Real.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hR x hx) (by positivity)
  have h₁ : dist (evalGrad G x) (evalGrad G (node d g)) ≤ (L:ℝ)*(denom d:ℝ)⁻¹ :=
    ((evalGrad G).lipschitzWith.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (near_node d x) L.coe_nonneg)
  have h₂ : dist (blow i ω (a k) (node d g)) (blow i ω (a k) x) ≤
      (bound i:ℝ)*(denom d:ℝ)⁻¹ := by
    rw [dist_comm]
    exact ((blow_lip _ _ _).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (near_node d x) (bound i).coe_nonneg)
  apply lt_of_le_of_lt (dist_triangle4 _ (evalGrad G (node d g)) (blow i ω (a k) (node d g)) _)
  rw [add_mul] at hd
  linarith [hk g hg]

theorem linear_limits (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process)) :
    ∃ (G : Test → Process → Pt) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ i, Measurable (G i)) ∧
      ∀ᵐ ω ∂(π : Measure Process), ∀ i K, IsCompact K →
        TendstoUniformlyOn (fun k => blow i ω (φ k).factorial) (evalGrad (G i ω)) atTop K := by
  obtain ⟨G,φ,hφ,hG,hw⟩ := nodes_converge ht
  exact ⟨G,φ,hφ,hG,hw.mono fun _ h i _ hK => uniform_nodes (h i) hK⟩

end
end BLBC.Sweep.Local

