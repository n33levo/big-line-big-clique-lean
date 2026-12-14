import BLBC.Section5.Fibers
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Order of disintegrated measures

Test the inequalities on a countable generating algebra. On the resulting
common full-measure set, approximate an arbitrary Borel set for the sum
of the two conditional measures.
-/
namespace BLBC.Sweep
open MeasureTheory Filter MeasurableSpace ProbabilityTheory
open scoped ENNReal NNReal symmDiff
noncomputable section

variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]

lemma le_of_generating_algebra {μ ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {C : Set (Set Y)} (hc : IsSetAlgebra C) (hg : ‹MeasurableSpace Y› = generateFrom C)
    (h : ∀ S ∈ C, μ S ≤ ν S) : μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro S hs
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hd : ∃ D : Set (Set Y), D.Countable ∧ D ⊆ C ∧ (μ + ν) (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr hc.univ_mem,by simp⟩
  obtain ⟨T,ht,hδ⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    hc.isSetRing hd hg hs (ENNReal.coe_pos.mpr hε)
  have h₁ : μ S ≤ μ T + μ (T ∆ S) := by
    refine (measure_le_inter_add_sdiff μ S T).trans (add_le_add
      (measure_mono Set.inter_subset_right) (measure_mono ?_))
    intro x hx
    exact Or.inr hx
  have h₂ : ν T ≤ ν S + ν (T ∆ S) := by
    refine (measure_le_inter_add_sdiff ν T S).trans (add_le_add
      (measure_mono Set.inter_subset_right) (measure_mono ?_))
    intro x hx
    exact Or.inl hx
  calc μ S
    _ ≤ (ν S + ν (T ∆ S)) + μ (T ∆ S) := h₁.trans (add_le_add ((h T ht).trans h₂) le_rfl)
    _ = ν S + (μ + ν) (T ∆ S) := by rw [add_apply]; ac_rfl
    _ ≤ _ := add_le_add le_rfl hδ.le

abbrev area : Measure Pt := volume.restrict Ω

/-- Rectangle formulation of a disintegration over the open region. -/
def Splits (ρ : Measure (Pt × Y)) (κ : Pt → Measure Y) : Prop :=
  (∀ S : Set Y, MeasurableSet S → Measurable (fun q => κ q S)) ∧
    ∀ E S, MeasurableSet E → MeasurableSet S →
      (∫⁻ q in E, κ q S ∂area) = ρ (E ×ˢ S)

variable {ρ σ : Measure (Pt × Y)} {κ η : Pt → Measure Y}

theorem Splits.le [CountablyGenerated Y] (hκ : Splits ρ κ) (hη : Splits σ η)
    [∀ q, IsFiniteMeasure (κ q)] [∀ q, IsFiniteMeasure (η q)]
    (h : ρ ≤ σ) : ∀ᵐ q ∂area, κ q ≤ η q := by
  let C := generateSetAlgebra (countableGeneratingSet Y)
  have hc : C.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have hg : ‹MeasurableSpace Y› = generateFrom C :=
    (generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet).symm
  have hs : ∀ᵐ q ∂area, ∀ S ∈ C, κ q S ≤ η q S := by
    apply (ae_ball_iff hc).mpr
    intro S hS
    have hm : MeasurableSet S := hg.symm ▸ measurableSet_generateFrom hS
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hκ.1 _ hm)
    intro E he _
    rw [hκ.2 E S he hm,hη.2 E S he hm]
    exact h _
  exact hs.mono fun _ hq => le_of_generating_algebra isSetAlgebra_generateSetAlgebra hg hq

theorem Splits.map (hκ : Splits ρ κ) {f : Y → Z} (hf : Measurable f) :
    Splits (ρ.map (Prod.map id f)) (fun q => (κ q).map f) := by
  constructor
  · intro S hS
    simp only [Measure.map_apply hf hS]
    exact hκ.1 _ (hf hS)
  · intro E S he hs
    simp only [Measure.map_apply hf hs,Measure.map_apply (measurable_id.prodMap hf) (he.prod hs)]
    exact hκ.2 E _ he (hf hs)

theorem Splits.smul (hκ : Splits ρ κ) (c : ℝ≥0) :
    Splits (c • ρ) (fun q => c • κ q) := by
  constructor
  · intro S hS
    exact (measurable_const (a := (c:ℝ≥0∞))).mul (hκ.1 _ hS)
  · intro E S he hs
    change (∫⁻ q in E, (c:ℝ≥0∞) * κ q S ∂area) = (c:ℝ≥0∞) * ρ (E ×ˢ S)
    rw [lintegral_const_mul _ (hκ.1 _ hs),hκ.2 _ _ he hs]

theorem pairAt_splits {μ : Measure PairMark} [IsFiniteMeasure μ]
    (ho : ∀ᵐ z ∂μ, 0 < z.2.1 ∧ z.2.1 < z.2.2 ∧ z.2.2 < 1)
    (ha : (μ.withDensity gapDensity).map Prod.fst = volume.restrict Ω) :
    Splits μ (pairAt μ) := by
  constructor
  · intro S hS
    exact (measurable_scale μ).mul (Kernel.measurable_coe μ.condKernel hS)
  · intro E S he hs
    rw [← lintegral_indicator he,← pairAt_integral ho ha (he.prod hs)]
    apply lintegral_congr
    intro q
    by_cases hq : q ∈ E <;> simp [Set.indicator,hq]

variable [StandardBorelSpace Y] [Nonempty Y]

def sliceAt (ρ : Measure (Pt × Y)) [IsFiniteMeasure ρ] (q : Pt) : Measure Y :=
  (ρ.fst.rnDeriv area q).toNNReal • ρ.condKernel q

instance (ρ : Measure (Pt × Y)) [IsFiniteMeasure ρ] (q : Pt) : IsFiniteMeasure (sliceAt ρ q) := by
  unfold sliceAt
  infer_instance

theorem sliceAt_splits [IsFiniteMeasure ρ] (h : ρ.fst ≪ area) : Splits ρ (sliceAt ρ) := by
  constructor
  · intro S hS
    exact (Measure.measurable_rnDeriv ρ.fst area).ennreal_toNNReal.coe_nnreal_ennreal.mul
      (Kernel.measurable_coe ρ.condKernel hS)
  · intro E S he hs
    have hm := Kernel.measurable_coe ρ.condKernel hs
    calc (∫⁻ q in E, sliceAt ρ q S ∂area)
      _ = ∫⁻ q in E, ρ.fst.rnDeriv area q * ρ.condKernel q S ∂area := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae (ρ.fst.rnDeriv_lt_top area)] with q hq
        change (↑(ρ.fst.rnDeriv area q).toNNReal : ℝ≥0∞) * _ = _
        rw [ENNReal.coe_toNNReal hq.ne]
        rfl
      _ = ∫⁻ q in E, ρ.condKernel q S ∂ρ.fst := setLIntegral_rnDeriv_mul h hm.aemeasurable he
      _ = ρ (E ×ˢ S) := by rw [← Measure.compProd_apply_prod he hs,Measure.disintegrate]

end
end BLBC.Sweep
