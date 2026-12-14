import BLBC.Section8.Invariant

/-!
# Identification of the averaging limit as conditional expectation
-/
namespace BLBC.Sweep.Spatial
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 550000

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {τ : Site → Ω → Ω} (ht : ∀ g, MeasurePreserving (τ g) μ μ)
  (hz : ∀ x, τ 0 x = x) (ha : ∀ i j x, τ i (τ j x) = τ (i+j) x)

variable {S : Set Ω}

lemma op_integral (hs : MeasurableSet[invariant τ] S) (i : Site) (f : Lp ℝ 1 μ) :
    (∫ x in S, op ht i f x ∂μ) = ∫ x in S, f x ∂μ := by
  have he := (ht i).restrict_preimage (invariant_le τ S hs)
  rw [invariant_set hs] at he
  have h : ⇑(op ht i f) =ᵐ[μ] ⇑f ∘ τ i := Lp.coeFn_compMeasurePreserving f (ht i)
  rw [integral_congr_ae (ae_restrict_of_ae h)]
  exact (integral_map he.measurable.aemeasurable
    (Lp.stronglyMeasurable f).aestronglyMeasurable).symm.trans (by rw [he.map_eq])

include hz ha in
lemma avg_integral (hs : MeasurableSet[invariant τ] S) (i : Site) (f : Lp ℝ 1 μ)
    {n : ℕ} (hn : 0 < n) :
    (∫ x in S, avg (op ht i) n f x ∂μ) = ∫ x in S, f x ∂μ := by
  simp only [avg,birkhoffAverage,birkhoffSum,id_eq,op_iterate ht hz ha]
  let G := fun k : ℕ => op ht (k • i) f
  have hi (k : ℕ) : Integrable (⇑(G k)) (μ.restrict S) := (L1.integrable_coeFn _).restrict
  have he := Lp.coeFn_smul (n:ℝ)⁻¹ (∑ k ∈ Finset.range n, G k)
  have he' := Lp.coeFn_finsetSum (Finset.range n) G
  change (∫ x in S, (((n:ℝ)⁻¹ • ∑ k ∈ Finset.range n, G k) : Lp ℝ 1 μ) x ∂μ) = _
  rw [integral_congr_ae (ae_restrict_of_ae he)]
  simp only [Pi.smul_apply]
  rw [integral_smul,
    integral_congr_ae (ae_restrict_of_ae he')]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun k _ => hi k)]
  simp only [G,op_integral ht hs,sum_const,card_range,nsmul_eq_mul,smul_eq_mul]
  rw [inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]

include hz ha in
theorem block_condExp [IsProbabilityMeasure μ] (f : Lp ℝ 1 μ) :
    ∃ y : Lp ℝ 1 μ, ⇑y =ᵐ[μ] μ[⇑f | invariant τ] ∧
      ∀ (a b : ℕ → ℕ) (g : ℕ → Site), Tendsto a atTop atTop → Tendsto b atTop atTop →
        Tendsto (fun n => block ht (a n) (b n) (g n) f) atTop (𝓝 y) := by
  obtain ⟨y,hy,hlim⟩ := block_limit ht hz ha f
  refine ⟨y,?_,hlim⟩
  apply ae_eq_condExp_of_forall_setIntegral_eq (invariant_le τ) (L1.integrable_coeFn f)
    (fun _ _ _ => (L1.integrable_coeFn y).integrableOn) _ (invariant_rep ht hz ha hy)
  intro S hs _
  have h₁ := hlim id id (fun _ => 0) tendsto_id tendsto_id
  have h₂ := ((continuous_setIntegral (μ := μ) (E := ℝ) S).tendsto y).comp h₁
  apply tendsto_nhds_unique h₂
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,id_eq,block,op_integral ht hs,avg_integral ht hz ha hs _ _ hn]

end
end BLBC.Sweep.Spatial

