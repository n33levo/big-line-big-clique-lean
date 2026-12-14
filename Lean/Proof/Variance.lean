import Proof.Product

/-! Page 30. Conditional first and second moments of a bounded test.
Calculate the real integral of the conditional squared deviation. -/
namespace BLBC.Sweep.Layers.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Local Second Spatial ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1400000

def expected (f : Pt → ℝ≥0∞) (m : Measure Pt) := ∫⁻ x, f x ∂m

def firstTest (f g : Pt → ℝ≥0∞) : PairTest := fun z => g z.1 * f z.2.1
def secondTest (f g : Pt → ℝ≥0∞) : PairTest := fun z => g z.1 * (f z.2.1 * f z.2.2)

lemma first_iid {f : Pt → ℝ≥0∞} (hf : Measurable f) (g : Pt → ℝ≥0∞)
    (q : Pt) (m : Measure Pt) [IsProbabilityMeasure m] :
    iid (firstTest f g) q m = g q * expected f m := by
  simp only [iid,firstTest,expected]
  rw [lintegral_const_mul _ (show Measurable (fun z : Pt × Pt => f z.1) from hf.comp measurable_fst),
    lintegral_prod (fun z : Pt × Pt => f z.1) (hf.comp measurable_fst).aemeasurable]
  simp

lemma second_iid {f : Pt → ℝ≥0∞} (hf : Measurable f) (g : Pt → ℝ≥0∞)
    (q : Pt) (m : Measure Pt) [IsProbabilityMeasure m] :
    iid (secondTest f g) q m = g q * (expected f m * expected f m) := by
  simp only [iid,secondTest,expected]
  rw [lintegral_const_mul _ (show Measurable (fun z : Pt × Pt => f z.1 * f z.2)
    from (hf.comp measurable_fst).mul (hf.comp measurable_snd)),
    lintegral_prod_mul hf.aemeasurable hf.aemeasurable]

lemma square_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x y : Ω → ℝ≥0∞} (hx : Measurable x) (hy : Measurable y)
    {C : ℝ≥0∞} (hc : C ≠ ∞) (hb : ∀ w, x w ≤ C)
    (h₁ : (∫⁻ w, x w * y w ∂μ) = ∫⁻ w, x w * x w ∂μ)
    (h₂ : (∫⁻ w, y w * y w ∂μ) = ∫⁻ w, x w * x w ∂μ) :
    ∀ᵐ w ∂μ, (y w).toReal = (x w).toReal := by
  have hfin : (∫⁻ w, x w * x w ∂μ) ≠ ∞ := by
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hc)
      (lintegral_le_const (ae_of_all μ (fun w => mul_le_mul' (hb w) (hb w))))
  have aux (a b : Ω → ℝ≥0∞) (ha : Measurable a) (hb' : Measurable b)
      (he : (∫⁻ w, a w * b w ∂μ) = ∫⁻ w, x w * x w ∂μ) :
      Integrable (fun w => (a w).toReal * (b w).toReal) μ ∧
      (∫ w, (a w).toReal * (b w).toReal ∂μ) = (∫⁻ w, x w * x w ∂μ).toReal := by
    have hm : Measurable (fun w => a w * b w) := ha.mul hb'
    have hi' : (∫⁻ w, a w * b w ∂μ) ≠ ∞ := he.symm ▸ hfin
    have hi₀ := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hi'
    have hi₁ := integral_toReal hm.aemeasurable (ae_lt_top hm hi')
    simp only [ENNReal.toReal_mul] at hi₀ hi₁
    exact ⟨hi₀,hi₁.trans (congrArg ENNReal.toReal he)⟩
  obtain ⟨i₁,e₁⟩ := aux x x hx hx rfl
  obtain ⟨i₂,e₂⟩ := aux x y hx hy h₁
  obtain ⟨i₃,e₃⟩ := aux y y hy hy h₂
  let d := fun w => (y w).toReal*(y w).toReal - 2*((x w).toReal*(y w).toReal) +
    (x w).toReal*(x w).toReal
  have hi : Integrable d μ := (i₃.sub (i₂.const_mul _)).add i₁
  have hd (w : Ω) : d w = ((y w).toReal - (x w).toReal)^2 := by unfold d; ring
  have hz : (∫ w, d w ∂μ) = 0 := by
    unfold d
    have hsub : Integrable (fun w => (y w).toReal*(y w).toReal -
        2*((x w).toReal*(y w).toReal)) μ := i₃.sub (i₂.const_mul _)
    rw [integral_add hsub i₁,integral_sub i₃ (i₂.const_mul 2),
      integral_const_mul,e₁,e₂,e₃]
    ring
  have hn : 0 ≤ᵐ[μ] d := ae_of_all μ fun w => (hd w).symm ▸ sq_nonneg _
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz] with w h
  change d w = 0 at h
  rw [hd] at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {Q : Set Pt} {π : ProbabilityMeasure Process}

variable (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1)
  (hc : (π : Measure Process).map Prod.fst = Local.centers Q) (hQ : MeasurableSet Q)
  (ha : Local.average π = target Q (pairLaw ξ κ))
  (hp : ∀ᵐ ω ∂(π : Measure Process), pairCount (component π ω) = gapProduct ξ (intensityScale ξ)
    ∧ OnLine ξ ω (component π ω))

include hξ hc hQ ha hp

theorem moments {f g : Pt → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    let x := fun ω : Process => expected f (original ξ κ (inverse ξ ω.1))
    let y := fun ω => expected f (inferred ξ π ω)
    (∫⁻ ω, g ω.1 * y ω ∂(π : Measure Process)) = (∫⁻ ω, g ω.1 * x ω ∂(π : Measure Process)) ∧
    (∫⁻ ω, g ω.1 * (y ω * y ω) ∂(π : Measure Process)) =
      ∫⁻ ω, g ω.1 * (x ω * x ω) ∂(π : Measure Process) := by
  have hm : Measurable (firstTest f g) := (hg.comp measurable_fst).mul (hf.comp measurable_snd.fst)
  have hn : Measurable (secondTest f g) := (hg.comp measurable_fst).mul
    ((hf.comp measurable_snd.fst).mul (hf.comp measurable_snd.snd))
  constructor
  · refine Eq.trans ?_ ((conditional_product hξ hc hQ ha hp hm).trans
      (lintegral_congr fun ω => first_iid hf g ω.1 _))
    apply lintegral_congr_ae
    filter_upwards [inferred_ae hξ hp] with ω h
    have := h.1
    exact (first_iid hf g ω.1 _).symm
  · refine Eq.trans ?_ ((conditional_product hξ hc hQ ha hp hn).trans
      (lintegral_congr fun ω => second_iid hf g ω.1 _))
    apply lintegral_congr_ae
    filter_upwards [inferred_ae hξ hp] with ω h
    have := h.1
    exact (second_iid hf g ω.1 _).symm

theorem conditional_variance {f : Pt → ℝ≥0∞} (hf : Measurable f)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hb : ∀ z, f z ≤ C) :
    ∀ᵐ ω ∂(π : Measure Process), (expected f (inferred ξ π ω)).toReal =
      (expected f (original ξ κ (inverse ξ ω.1))).toReal := by
  let g := fun q => expected f (original ξ κ (inverse ξ q))
  have hg : Measurable g := ((Measure.measurable_lintegral hf).comp
    (original_meas ξ κ)).comp (by unfold inverse; fun_prop)
  have hx : ∀ ω : Process, g ω.1 ≤ C := by
    intro ω
    exact (lintegral_le_const (ae_of_all _ hb)).trans (by simp)
  have hy : Measurable (fun ω => expected f (inferred ξ π ω)) :=
    (Measure.measurable_lintegral hf).comp ((inferred_meas ξ π).mono (invariant_le shift) le_rfl)
  apply square_zero (hg.comp measurable_fst) hy hC hx
  · exact (moments hξ hc hQ ha hp hf hg).1
  · simpa only [one_mul,Function.comp_apply] using
      (moments hξ hc hQ ha hp hf (measurable_const (a := (1:ℝ≥0∞)))).2

end
end BLBC.Sweep.Layers.AsWritten
