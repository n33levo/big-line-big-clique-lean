import BLBC.Section7.Density

/-!
# The two-point measure in equation (17)
-/
namespace BLBC.Sweep.Second
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

def markKernel (ξ : Measure ℝ) (κ : VelocityKernel) : Kernel Pt EndMark :=
  Kernel.const Pt ξ ⊗ₖ κ.comap (fun z : Pt × ℝ => (z.2,line (inverse ξ z.1) z.2))
    (by unfold line inverse; fun_prop)

instance (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (κ : VelocityKernel)
    [IsMarkovKernel κ] : IsMarkovKernel (markKernel ξ κ) := by
  unfold markKernel
  infer_instance

def weight (ξ : Measure ℝ) (d : PairData) := jac ξ (d.2.1.1,d.2.2.1)
def pairLaw (ξ : Measure ℝ) (κ : VelocityKernel) : Measure PairData :=
  (volume ⊗ₘ (markKernel ξ κ ×ₖ markKernel ξ κ)).withDensity (weight ξ)

def ascending := {e : Endpoints | e.1.1.1 < e.2.1.1}
def push (ξ : Measure ℝ) (μ : Measure Label) :=
  ((μ.prod μ).restrict ascending).map (limitData ξ)

lemma ascending_meas : MeasurableSet ascending := measurableSet_lt (by fun_prop) (by fun_prop)

lemma weight_meas (ξ : Measure ℝ) : Measurable (weight ξ) :=
  (jac_meas ξ).comp (by fun_prop)

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] {κ : VelocityKernel} [IsMarkovKernel κ]
  {μ : Measure Label} {F : PairData → ℝ≥0∞} {Q : Set Pt}

lemma markKernel_apply (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (κ : VelocityKernel)
    [IsMarkovKernel κ] (q : Pt) : markKernel ξ κ q = Λ ξ κ (inverse ξ q) := by
  rw [markKernel,Kernel.compProd_apply_eq_compProd_sectR,Kernel.const_apply]
  rfl

lemma pairLaw_integral (κ : VelocityKernel) [IsMarkovKernel κ] (hf : Measurable F) :
    (∫⁻ z, F z ∂pairLaw ξ κ) = ∫⁻ q, mean ξ κ F q := by
  rw [pairLaw,lintegral_withDensity_eq_lintegral_mul _ (weight_meas ξ) hf,
    Measure.lintegral_compProd ((weight_meas ξ).mul hf)]
  simp_rw [Kernel.prod_apply,markKernel_apply]
  rfl

lemma push_integral (μ : Measure Label) (hf : Measurable F) :
    (∫⁻ z, F z ∂push ξ μ) = ∫⁻ e, sampled ξ F e ∂μ.prod μ := by
  rw [push,lintegral_map hf limitData_meas,← lintegral_indicator ascending_meas]
  apply lintegral_congr
  intro e
  by_cases h : e ∈ ascending
  · rw [indicator_of_mem h,sampled,ite_eq_left (show e.1.1.1 < e.2.1.1 from h)]
  · rw [indicator_of_notMem h,sampled,ite_eq_right (show ¬ e.1.1.1 < e.2.1.1 from h)]

def over (Q : Set Pt) := (Prod.fst : PairData → Pt) ⁻¹' Q

lemma over_meas (hQ : MeasurableSet Q) : MeasurableSet (over Q) := hQ.preimage measurable_fst

lemma law_null (κ : VelocityKernel) [IsMarkovKernel κ] (hQ : MeasurableSet Q)
    (h0 : volume Q = 0) : pairLaw ξ κ (over Q) = 0 := by
  rw [← lintegral_indicator_one (over_meas hQ),
    pairLaw_integral κ (measurable_one.indicator (over_meas hQ))]
  have he := measure_eq_zero_iff_ae_notMem.mp h0
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
  filter_upwards [he] with q hq
  have hz (b : Marks) : (q,b) ∉ over Q := hq
  simp only [mean,pairDensity,indicator_of_notMem (hz _),mul_zero,lintegral_zero]

theorem law_restrict [NullSingletonClass ξ] (hj : (ξ.prod unitVolume) ⊗ₘ κ = μ)
    (hξ : ∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) (hQ : MeasurableSet Q)
    (hs : Q ⊆ linear ξ '' domain) :
    (push ξ μ).restrict (over Q) = (pairLaw ξ κ).restrict (over Q) := by
  ext S hS
  have hm := hS.inter (over_meas hQ)
  rw [Measure.restrict_apply hS,Measure.restrict_apply hS,← lintegral_indicator_one hm,
    ← lintegral_indicator_one (μ := pairLaw ξ κ) hm,
    push_integral μ (measurable_one.indicator hm),
    pairLaw_integral κ (measurable_one.indicator hm)]
  apply density hj hξ (measurable_one.indicator hm)
  intro q hq b
  exact indicator_of_notMem (fun h : (q,b) ∈ S ∩ over Q => hq (hs h.2)) _

end
end BLBC.Sweep.Second
