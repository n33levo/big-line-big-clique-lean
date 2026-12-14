import Paper.Display.Conditional
import BLBC.Section8.InvariantGradient

/-! Page 24. Test the conditional measure identity with continuous
functions, retaining a Borel centre event in the averaging measure. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Second
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1200000


variable {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} {Y : Ω → Measure Pt}

lemma bind_nonneg (hm : Measurable Y) {F : Pt → ℝ≥0∞} (hf : Measurable F)
    (hi : (∫⁻ z, F z ∂π.bind Y) ≠ ∞) :
    Integrable (fun ω => (∫⁻ z, F z ∂Y ω).toReal) π ∧
      (∫ ω, (∫⁻ z, F z ∂Y ω).toReal ∂π) = (∫⁻ z, F z ∂π.bind Y).toReal := by
  rw [Measure.lintegral_bind hm.aemeasurable hf.aemeasurable] at hi ⊢
  have h : Measurable (fun ω => ∫⁻ z, F z ∂Y ω) :=
    (Measure.measurable_lintegral hf).comp hm
  exact ⟨integrable_toReal_of_lintegral_ne_top h.aemeasurable hi,
    integral_toReal h.aemeasurable (ae_lt_top h hi)⟩

lemma bind_real (hm : Measurable Y) {F : Pt → ℝ} (hf : Measurable F)
    (hi : Integrable F (π.bind Y)) (hw : ∀ᵐ ω ∂π, Integrable F (Y ω)) :
    Integrable (fun ω => ∫ z, F z ∂Y ω) π ∧
      (∫ ω, (∫ z, F z ∂Y ω) ∂π) = ∫ z, F z ∂π.bind Y := by
  have hp : (∫⁻ z, ENNReal.ofReal (F z) ∂π.bind Y) ≠ ∞ :=
    ne_top_of_le_ne_top hi.hasFiniteIntegral.ne (lintegral_mono fun _ => by rw [← ofReal_norm,Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
  have hn : (∫⁻ z, ENNReal.ofReal (-F z) ∂π.bind Y) ≠ ∞ :=
    ne_top_of_le_ne_top hi.neg.hasFiniteIntegral.ne (lintegral_mono fun _ => by rw [← ofReal_norm,Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
  obtain ⟨ip,ep⟩ := bind_nonneg hm hf.ennreal_ofReal hp
  obtain ⟨ine,en⟩ := bind_nonneg hm (show Measurable (fun p => -F p) from hf.neg).ennreal_ofReal hn
  have he := hw.mono fun ω h => integral_eq_lintegral_pos_part_sub_lintegral_neg_part h
  refine ⟨(ip.sub ine).congr (EventuallyEq.symm he),?_⟩
  rw [integral_congr_ae (show (fun ω => ∫ z, F z ∂Y ω) =ᵐ[π] _ from he),
    integral_sub ip ine,ep,en,integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]

def centeredTest (ξ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) := f x - ∫ t, f t ∂ξ
def tensor (g : ℝ → ℝ) (p : Pt) := g p.1 * g p.2

lemma tensor_integral (ξ μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ≥0∞)
    (f : ℝ → ℝ) (hi : Integrable f μ) :
    (∫ p, tensor (centeredTest ξ f) p ∂(c • μ.prod μ)) =
      c.toReal * ((∫ t, f t ∂μ) - ∫ t, f t ∂ξ)^2 := by
  unfold tensor
  rw [integral_smul_measure,smul_eq_mul,integral_prod_mul]
  simp only [centeredTest,integral_sub hi (integrable_const _),
    integral_const,probReal_univ,one_smul,sq]

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] {b : ℝ≥0∞}

theorem continuous_square (hm : Measurable Y) (hb : b ≠ ∞)
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (he : π.bind Y = b • ξ.prod ξ)
    (hy : ∀ᵐ ω ∂π, ∃ (μ : Measure ℝ) (c : ℝ≥0∞), IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) ∧ c ≠ ∞ ∧ Y ω = c • μ.prod μ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun ω => ∫ p, tensor (centeredTest ξ f) p ∂Y ω) π ∧
      (∫ ω, (∫ p, tensor (centeredTest ξ f) p ∂Y ω) ∂π) = 0 := by
  have hc : Continuous (tensor (centeredTest ξ f)) := by
    unfold tensor centeredTest
    fun_prop
  have h : Integrable (tensor (centeredTest ξ f)) (π.bind Y) := by
    rw [he]
    exact (integrable_on_square hξ hc).smul_measure hb
  have h' : ∀ᵐ ω ∂π, Integrable (tensor (centeredTest ξ f)) (Y ω) := by
    filter_upwards [hy] with ω hω
    obtain ⟨μ,c,hμ,hx,ht,e⟩ := hω
    rw [e]
    exact (integrable_on_square hx hc).smul_measure ht
  obtain ⟨hi,ha⟩ := bind_real hm hc.measurable h h'
  refine ⟨hi,?_⟩
  rw [ha,he,tensor_integral ξ ξ b f (integrable_on_unit hξ hf),sub_self]
  ring

end
end BLBC.Sweep.Local.AsWritten
