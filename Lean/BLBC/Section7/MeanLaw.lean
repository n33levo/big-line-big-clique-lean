import BLBC.Section7.EmpiricalPairs
import BLBC.Section7.Restriction
import Mathlib.Analysis.Convex.Measure

/-!
# Equation (17) for the second sweep

The limiting intensity is obtained from the disintegration (16).
The result applies on every closed convex subset of the interior
prefix region, including the squares used for sampling in Section 8.
-/
namespace BLBC.Sweep.Second
open MeasureTheory ProbabilityTheory Topology Filter Set BoundedContinuousFunction
noncomputable section

lemma domain_iff (p : Pt) :
    p ∈ domain ↔ line p 0 ∈ Ioo (0:ℝ) 1 ∧ line p 1 ∈ Ioo (0:ℝ) 1 := by
  constructor
  · exact fun h => ⟨h _ ⟨le_rfl,zero_le_one⟩,h _ ⟨zero_le_one,le_rfl⟩⟩
  · rintro ⟨h₀,h₁⟩ x hx
    have he : line p x = (1-x) • line p 0 + x • line p 1 := by
      simp [line]
      ring
    rw [he]
    exact (convex_Ioo (0:ℝ) 1) h₀ h₁ (sub_nonneg.mpr hx.2) hx.1 (by ring)

lemma domain_open : IsOpen domain := by
  rw [show domain = (fun p => line p 0) ⁻¹' Ioo (0:ℝ) 1 ∩
        (fun p => line p 1) ⁻¹' Ioo (0:ℝ) 1 from Set.ext domain_iff]
  exact (isOpen_Ioo.preimage (by unfold line; fun_prop)).inter
    (isOpen_Ioo.preimage (by unfold line; fun_prop))

lemma region_open {ξ : Measure ℝ} (hd : 0 < detA ξ) : IsOpen (linear ξ '' domain) := by
  rw [show linear ξ '' domain = inverse ξ ⁻¹' domain from Set.ext (linear_preimage hd)]
  exact domain_open.preimage (by unfold inverse; fun_prop)

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {ν : ProbabilityMeasure Pt} {μ : ProbabilityMeasure Label} {κ : VelocityKernel} [IsMarkovKernel κ]
  {A : ℕ → Finset Pt} {v : ℕ → Pt → Pt} {Q : Set Pt}

lemma null_boundary (hj : (ξ.prod unitVolume) ⊗ₘ κ = (μ : Measure Label))
    (hξ : ∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) (hQ : IsClosed Q) (hc : Convex ℝ Q)
    (hs : Q ⊆ linear ξ '' domain) :
    (fullLimit ξ μ : Measure PairData) (frontier (over Q)) = 0 := by
  let _ : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hb : volume (frontier Q) = 0 := hc.addHaar_frontier volume
  have he := law_restrict hj hξ measurableSet_frontier (hQ.frontier_subset.trans hs)
  have hm := over_meas (Q := frontier Q) measurableSet_frontier
  have hz := congrArg (fun m : Measure PairData => m (over (frontier Q))) he
  simp only [Measure.restrict_apply hm,inter_self,law_null κ measurableSet_frontier hb] at hz
  exact measure_mono_null (continuous_fst.frontier_preimage_subset Q) hz

theorem mean_law (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (hj : (ξ.prod unitVolume) ⊗ₘ κ = (μ : Measure Label))
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (ha : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν))
    (hw : Tendsto (fun n => joint (A n) (v n)) atTop (𝓝 μ))
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hQ : IsClosed Q) (hc : Convex ℝ Q) (hs : Q ⊆ linear ξ '' domain) :
    ∃ m : FiniteMeasure PairData, (m : Measure PairData) = (pairLaw ξ κ).restrict (over Q) ∧
      Tendsto (fun n => (empiricalPairs (A n) (v n)).restrict (over Q)) atTop (𝓝 m) := by
  have hf : (μ : Measure Label).fst = ξ.prod unitVolume := by
    rw [← hj,Measure.fst_compProd]
  refine ⟨(fullLimit ξ μ).restrict (over Q),law_restrict hj hξ hQ.measurableSet hs,?_⟩
  exact restrict_limit (pairs_limit he hf hξ hn ha hw hx) (over_meas hQ.measurableSet)
    (null_boundary hj hξ hQ hc hs)

theorem interior_mean (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (hj : (ξ.prod unitVolume) ⊗ₘ κ = (μ : Measure Label))
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (ha : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν))
    (hw : Tendsto (fun n => joint (A n) (v n)) atTop (𝓝 μ))
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (F : PairData →ᵇ ℝ) (hs : InteriorTest ξ F) :
    Tendsto (fun n => ∫ z, F z ∂(empiricalPairs (A n) (v n) : Measure PairData)) atTop
      (𝓝 (∫ z, F z ∂pairLaw ξ κ)) := by
  have hf : (μ : Measure Label).fst = ξ.prod unitVolume := by
    rw [← hj,Measure.fst_compProd]
  have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (pairs_limit he hf hξ hn ha hw hx) F
  have he' : ∀ z ∉ over (linear ξ '' domain), F z = 0 := fun _ h => hs _ h _
  have hlim : (∫ z, F z ∂push ξ (μ : Measure Label)) = ∫ z, F z ∂pairLaw ξ κ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he',
      law_restrict hj hξ (region_open (det_pos hξ)).measurableSet (Subset.refl _),
      setIntegral_eq_integral_of_forall_compl_eq_zero he']
  rw [← hlim]
  exact ht

end
end BLBC.Sweep.Second
