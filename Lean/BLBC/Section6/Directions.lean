import BLBC.Section5.Main
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# The rank derivative as a measurable field of directions
-/
namespace BLBC.Sweep
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section

abbrev rho (P : Measure Pt) := (rankDerivative P).variation

def direction (P : Measure Pt) (x : ℝ) : Pt :=
  ((derivative P).1.rnDeriv (rho P) x,(derivative P).2.rnDeriv (rho P) x)

lemma direction_meas (P : Measure Pt) : Measurable (direction P) :=
  (SignedMeasure.measurable_rnDeriv _ _).prodMk (SignedMeasure.measurable_rnDeriv _ _)

lemma direction_integrable (P : Measure Pt) : Integrable (direction P) (rho P) :=
  (SignedMeasure.integrable_rnDeriv _ _).prodMk (SignedMeasure.integrable_rnDeriv _ _)

lemma direction_apply (P : Measure Pt) {S : Set ℝ} (hs : MeasurableSet S) :
    (∫ x in S, direction P x ∂rho P) = onSet P S := by
  have h {σ : SignedMeasure ℝ} (hv : ∀ A, rankDerivative P A = 0 → σ A = 0) :
      (∫ x in S, σ.rnDeriv (rho P) x ∂rho P) = σ S := by
    have hac : σ ≪ᵥ (rho P).toENNRealVectorMeasure := by
      apply VectorMeasure.AbsolutelyContinuous.mk
      intro A ha hz
      rw [Measure.toENNRealVectorMeasure_apply_measurable ha] at hz
      exact hv _ ((VectorMeasure.variation_apply_eq_zero ha).mp hz A (Subset.refl _) ha)
    rw [← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv σ (rho P)) hs,
      SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ hac]
  apply Prod.ext
  · rw [fst_integral (direction_integrable P).integrableOn]
    exact h (σ := (derivative P).1) (fun _ hz => congrArg Prod.fst hz)
  · rw [snd_integral (direction_integrable P).integrableOn]
    exact h (σ := (derivative P).2) (fun _ hz => congrArg Prod.snd hz)

lemma direction_ne_zero (P : Measure Pt) : ∀ᵐ x ∂rho P, direction P x ≠ 0 := by
  have h : MeasurableSet {x | direction P x = 0} :=
    measurableSet_eq_fun (direction_meas P) measurable_const
  rw [ae_iff]
  simp only [not_not]
  apply (VectorMeasure.variation_apply_eq_zero h).mpr
  intro A ha hA
  rw [rankDerivative_apply,← direction_apply P hA]
  apply setIntegral_eq_zero_of_forall_eq_zero
  exact fun x hx => ha hx

def detField (P : Measure Pt) (p : Pt) := det2 (direction P p.1) (direction P p.2)

lemma detField_meas (P : Measure Pt) : Measurable (detField P) := by
  have h := direction_meas P
  unfold detField det2
  fun_prop

lemma detField_integrable (P : Measure Pt) :
    Integrable (detField P) ((rho P).prod (rho P)) := by
  have h := direction_integrable P
  exact (h.fst.mul_prod h.snd).sub (h.snd.mul_prod h.fst)

lemma detField_rectangle (P : Measure Pt) {A B : Set ℝ} (ha : MeasurableSet A)
    (hb : MeasurableSet B) :
    (∫ p in A ×ˢ B, detField P p ∂(rho P).prod (rho P)) = det2 (onSet P A) (onSet P B) := by
  have h := direction_integrable P
  unfold detField det2
  rw [integral_sub (h.fst.mul_prod h.snd).integrableOn (h.snd.mul_prod h.fst).integrableOn,
    setIntegral_prod_mul (fun x => (direction P x).1) (fun x => (direction P x).2),
    setIntegral_prod_mul (fun x => (direction P x).2) (fun x => (direction P x).1),
    ← fst_integral h.integrableOn,← snd_integral h.integrableOn,← snd_integral h.integrableOn,
    ← fst_integral h.integrableOn,direction_apply P ha,direction_apply P hb]

theorem density_exterior (P : Measure Pt) :
    ((rho P).prod (rho P)).withDensityᵥ (detField P) = exterior (derivative P) := by
  have h (A B : Set ℝ) (ha : MeasurableSet A) (hb : MeasurableSet B) :
      ((rho P).prod (rho P)).withDensityᵥ (detField P) (A ×ˢ B) =
        exterior (derivative P) (A ×ˢ B) := by
    rw [withDensityᵥ_apply (detField_integrable P) (ha.prod hb),exterior_apply,detField_rectangle P ha hb]
  apply VectorMeasure.ext_of_generateFrom _ _ generateFrom_prod.symm isPiSystem_prod
  · rw [← univ_prod_univ]
    exact h _ _ MeasurableSet.univ MeasurableSet.univ
  · rintro _ ⟨A,hA,B,hB,rfl⟩
    exact h A B hA hB

def increasingPairs := {p : Pt | p.1 < p.2}

lemma increasing_meas : MeasurableSet increasingPairs := measurableSet_lt measurable_fst measurable_snd

variable {P : Measure Pt} [IsFiniteMeasure P]

theorem pair_density (hr : Rectangles P) (ho : ∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1)
    {S : Set Pt} (hs : MeasurableSet S) :
    (∫ p in S ∩ increasingPairs, detField P p ∂(rho P).prod (rho P)) = P.real S := by
  rw [← withDensityᵥ_apply (detField_integrable P) (hs.inter increasing_meas),density_exterior,
    ← VectorMeasure.restrict_apply _ increasing_meas hs,increasingPairs,exterior_restrict hr ho,
    Measure.toSignedMeasure_apply_measurable hs]

lemma detField_nonneg (hr : Rectangles P) (ho : ∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1) :
    ∀ᵐ p ∂(rho P).prod (rho P), p.1 < p.2 → 0 ≤ detField P p := by
  apply (ae_restrict_iff' increasing_meas).mp
  apply ae_nonneg_of_forall_setIntegral_nonneg (detField_integrable P).integrableOn
  intro S hs _
  rw [Measure.restrict_restrict hs,pair_density hr ho hs]
  exact measureReal_nonneg

lemma detField_pos (hr : Rectangles P) (ho : ∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1) :
    ∀ᵐ p ∂P, 0 < detField P p := by
  rw [ae_iff]
  simp only [not_lt]
  have hs : MeasurableSet {p | detField P p ≤ 0} := measurableSet_le (detField_meas _) measurable_const
  apply (measureReal_eq_zero_iff (measure_ne_top P _)).mp
  apply le_antisymm _ measureReal_nonneg
  rw [← pair_density hr ho hs]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem (hs.inter increasing_meas)] with p hp
  exact hp.1

end
end BLBC.Sweep
