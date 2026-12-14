import BLBC.Section6.Directions

/-! §6.3. Write any two finite signed coordinates as a Euclidean unit
direction against a common finite positive measure. The initial density
uses the sum of the two coordinate variations. -/
namespace BLBC.Sweep.Manuscript.Atoms
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 3000
variable {P : Measure Pt} [IsFiniteMeasure P] {T : Measure Triple} [IsFiniteMeasure T]
    {B L : ℝ≥0} {a s w : ℝ} {ρ : Measure ℝ} [IsFiniteMeasure ρ] {b : ℝ → Pt}

def length (p : Pt) := Real.sqrt (p.1^2+p.2^2)
def unit (p : Pt) : Pt := if p = 0 then (1,0) else (length p)⁻¹ • p

lemma length_nn (p) : 0 ≤ length p := Real.sqrt_nonneg _
lemma length_sq (p) : (length p)^2 = p.1^2 + p.2^2 := Real.sq_sqrt (by positivity)
lemma length_pos {p} (hp : p ≠ 0) : length p ≠ 0 := by
  intro h
  have he := length_sq p
  rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
  apply hp
  exact Prod.ext (show p.1 = 0 by nlinarith [sq_nonneg p.2])
    (show p.2 = 0 by nlinarith [sq_nonneg p.1])
lemma unit_sq (p) : (unit p).1^2 + (unit p).2^2 = 1 := by
  unfold unit
  split
  · norm_num
  · rename_i h
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,← mul_add,← length_sq,inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero _ (length_pos h))

lemma unit_meas : Measurable unit := by
  unfold unit length
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (by fun_prop)

lemma polar (hb : Measurable b) (hi : Integrable b ρ) :
    ∃ (μ : Measure ℝ) (u : ℝ → Pt), IsFiniteMeasure μ ∧ Measurable u ∧ Integrable u μ ∧
      (∀ x, (u x).1^2 + (u x).2^2 = 1) ∧
      ∀ S, MeasurableSet S → (∫ x in S, u x ∂μ) = ∫ x in S, b x ∂ρ := by
  let l := fun x => length (b x)
  let u := unit ∘ b
  have hl : Measurable l := by unfold l length; fun_prop
  have hi' : Integrable l ρ := by
    refine (hi.fst.norm.add hi.snd.norm).mono' hl.aestronglyMeasurable (.of_forall fun x => ?_)
    simp only [Pi.add_apply,l,Real.norm_eq_abs,abs_of_nonneg (length_nn _)]
    nlinarith [length_sq (b x),sq_abs (b x).1,sq_abs (b x).2,
      abs_nonneg (b x).1,abs_nonneg (b x).2,mul_nonneg (abs_nonneg (b x).1) (abs_nonneg (b x).2)]
  let μ := ρ.withDensity (fun x => ENNReal.ofReal (l x))
  have hμ : IsFiniteMeasure μ := by
    constructor
    rw [show μ = ρ.withDensity _ from rfl,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hi' (.of_forall fun _ => length_nn _)]
    exact ENNReal.ofReal_lt_top
  have hu : Measurable u := unit_meas.comp hb
  refine ⟨μ,u,hμ,hu,?_,fun _ => unit_sq _,?_⟩
  · refine Integrable.of_bound hu.aestronglyMeasurable 1 (.of_forall fun x => ?_)
    have h : (u x).1^2 + (u x).2^2 = 1 := unit_sq _
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
    constructor <;> constructor <;> nlinarith [sq_nonneg (u x).1,sq_nonneg (u x).2]
  intro S hS
  unfold μ
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hl.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _ hS]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (show 0 ≤ l x from length_nn _)]
  simp only [u,Function.comp_apply,unit,l]
  split
  · rename_i h
    simp [h,length]
  · rename_i h
    exact smul_inv_smul₀ (length_pos h) _

lemma signed_density (σ τ : SignedMeasure ℝ) :
    ∃ (μ : Measure ℝ) (u : ℝ → Pt), IsFiniteMeasure μ ∧ Measurable u ∧ Integrable u μ ∧
      (∀ x, (u x).1^2 + (u x).2^2 = 1) ∧
      ∀ S, MeasurableSet S → (∫ x in S, u x ∂μ) = (σ S,τ S) := by
  let μ := σ.variation + τ.variation
  let := finite_variation σ
  let := finite_variation τ
  let : IsFiniteMeasure μ := by unfold μ; infer_instance
  let u := fun x => (σ.rnDeriv μ x,τ.rnDeriv μ x)
  have hu : Measurable u := (SignedMeasure.measurable_rnDeriv _ _).prodMk
    (SignedMeasure.measurable_rnDeriv _ _)
  have hi : Integrable u μ := (SignedMeasure.integrable_rnDeriv _ _).prodMk
    (SignedMeasure.integrable_rnDeriv _ _)
  obtain ⟨ρ,b,hρ,hb,hi',hn,he⟩ := polar hu hi
  refine ⟨ρ,b,hρ,hb,hi',hn,fun S hs => (he S hs).trans ?_⟩
  have h (m : SignedMeasure ℝ) (hm : m.variation ≤ μ) :
      (∫ x in S, m.rnDeriv μ x ∂μ) = m S := by
    have hac : m ≪ᵥ μ.toENNRealVectorMeasure := by
      apply VectorMeasure.AbsolutelyContinuous.mk
      intro A ha hz
      rw [Measure.toENNRealVectorMeasure_apply_measurable ha] at hz
      have h₀ := le_antisymm ((hm A).trans hz.le) bot_le
      exact (VectorMeasure.variation_apply_eq_zero ha).mp h₀ A (Subset.refl _) ha
    rw [← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv m μ) hs,
      SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ hac]
  exact Prod.ext ((fst_integral hi.integrableOn).trans (h σ (fun _ => le_self_add)))
    ((snd_integral hi.integrableOn).trans (h τ (fun _ => le_add_self)))

end
end BLBC.Sweep.Manuscript.Atoms
