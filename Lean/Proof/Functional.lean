import BLBC.Section8.Dense
import Mathlib.LinearAlgebra.Countable
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1700000


open Spatial

/-! Page 21. Construct the functional before identifying it with the conditional
kernel. The same test space handles the joint mark, hence also its marginals. -/

def rationalTests := Submodule.span ℚ (Set.range checks)

instance countable_rationalTests : Countable rationalTests := by
  unfold rationalTests
  infer_instance

def rationalCheck (n : ℕ) : rationalTests :=
  ⟨checks n, Submodule.subset_span (Set.mem_range_self n)⟩

lemma rational_dense : DenseRange rationalTests.subtype :=
  (show Dense (Set.range checks) from checks_dense).mono (fun _ hx => by
    obtain ⟨n,hn⟩ := hx
    exact ⟨rationalCheck n,hn⟩)

lemma rational_one : (1 : C(Details,ℝ)) ∈ rationalTests := (rationalCheck 0).property

variable (π : ProbabilityMeasure Process)

def evaluations (ω : Process) (f : rationalTests) : ℝ :=
  (π : Measure Process)[readCell (f : C(Details,ℝ)) | invariant shift] ω

def totalCount (ω : Process) : ℝ :=
  (π : Measure Process)[population | invariant shift] ω

lemma at_one (ω : Process) : evaluations π ω (rationalCheck 0) = totalCount π ω := by
  have h : readCell (1 : C(Details,ℝ)) = population := by
    ext u
    simp [readCell,population]
  change (π : Measure Process)[readCell (1 : C(Details,ℝ)) | invariant shift] ω = _
  rw [h]
  rfl

variable [IsFiniteMeasure (average π)]

theorem rational_functional :
    ∀ᵐ ω ∂(π : Measure Process), 0 ≤ totalCount π ω ∧
      ∃ L : rationalTests →ₗ[ℚ] ℝ, (∀ f, L f = evaluations π ω f) ∧
        (∀ f : rationalTests, 0 ≤ (f : C(Details,ℝ)) → 0 ≤ L f) ∧
        ∀ f, ‖L f‖ ≤ totalCount π ω * ‖(f : C(Details,ℝ))‖ := by
  have hi := population_int (π := π)
  have hadd : ∀ᵐ ω ∂(π : Measure Process), ∀ f g : rationalTests,
      evaluations π ω (f+g) = evaluations π ω f + evaluations π ω g := by
    refine ae_all_iff.mpr fun f => ae_all_iff.mpr fun g => ?_
    have he : readCell ((f+g : rationalTests) : C(Details,ℝ)) =
        readCell (f : C(Details,ℝ)) + readCell (g : C(Details,ℝ)) := by
      ext u
      simp [readCell,sum_add_distrib]
    simp only [evaluations,he]
    exact condExp_add (readCell_int hi _) (readCell_int hi _) _
  have hsmul : ∀ᵐ ω ∂(π : Measure Process), ∀ (r : ℚ) (f : rationalTests),
      evaluations π ω (r • f) = r • evaluations π ω f := by
    refine ae_all_iff.mpr fun r => ae_all_iff.mpr fun f => ?_
    have he : readCell ((r • f : rationalTests) : C(Details,ℝ)) =
        (r:ℝ) • readCell (f : C(Details,ℝ)) := by
      ext u
      simp [readCell, Rat.smul_def, Finset.mul_sum]
    simp only [evaluations,he,Rat.smul_def]
    exact condExp_smul (r:ℝ) (readCell (f : C(Details,ℝ))) _
  have hpos : ∀ᵐ ω ∂(π : Measure Process), ∀ f : rationalTests,
      0 ≤ (f : C(Details,ℝ)) → 0 ≤ evaluations π ω f := by
    refine ae_all_iff.mpr fun f => ?_
    by_cases hf : 0 ≤ (f : C(Details,ℝ))
    · have h := condExp_nonneg (m := invariant shift) (μ := (π : Measure Process))
        (f := readCell (f : C(Details,ℝ))) (ae_of_all _ fun ω =>
          Finset.sum_nonneg fun k _ => hf (detail ω k))
      exact h.mono fun _ hu _ => hu
    exact ae_of_all _ fun _ h => (hf h).elim
  have hb : ∀ᵐ ω ∂(π : Measure Process), ∀ f : rationalTests,
      ‖evaluations π ω f‖ ≤ totalCount π ω * ‖(f : C(Details,ℝ))‖ := by
    refine ae_all_iff.mpr fun f => ?_
    let g := (f : C(Details,ℝ))
    have h₁ := norm_condExp_le (μ := (π : Measure Process)) (m := invariant shift) (readCell g)
    have h₂ := condExp_mono (m := invariant shift) (readCell_int hi g).norm
      (hi.const_mul ‖g‖) (ae_of_all _ fun ω => (readCell_bound g ω).trans_eq (mul_comm _ _))
    have h₃ := condExp_smul (μ := (π : Measure Process)) ‖g‖ population (invariant shift)
    filter_upwards [h₁,h₂,h₃] with ω h₁ h₂ h₃
    exact (h₁.trans h₂).trans_eq (h₃.trans (mul_comm _ _))
  filter_upwards [hadd,hsmul,hpos,hb] with ω ha hs hp hb
  refine ⟨?_,⟨⟨evaluations π ω,ha⟩,hs⟩,fun _ => rfl,hp,hb⟩
  rw [← at_one]
  exact hp _ (show (0 : C(Details,ℝ)) ≤ 1 from zero_le_one)

/-- Extend the rational functional with its count bound. Positivity of the
real extension follows by applying the same bound to ‖f‖·1 − f. -/
lemma positive_extension (L : rationalTests →ₗ[ℚ] ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h1 : L (rationalCheck 0) = c)
    (hb : ∀ f, ‖L f‖ ≤ c * ‖(f : C(Details,ℝ))‖) :
    ∃ F : C(Details,ℝ) →L[ℝ] ℝ, ‖F‖ ≤ c ∧ (∀ f : rationalTests, F f = L f) ∧
      ∀ f, 0 ≤ f → 0 ≤ F f := by
  let E := L.extendOfNorm rationalTests.subtype
  let F : C(Details,ℝ) →L[ℝ] ℝ := E.toLinearMap.toAddMonoidHom.toRealLinearMap E.continuous
  have hF (f : rationalTests) : F f = L f :=
    LinearMap.extendOfNorm_eq rational_dense ⟨c,hb⟩ f
  have hB (f : C(Details,ℝ)) : ‖F f‖ ≤ c * ‖f‖ :=
    LinearMap.norm_extendOfNorm_apply_le (f := L) rational_dense c hb f
  refine ⟨F,F.opNorm_le_bound hc hB,hF,fun f hf => ?_⟩
  have hconst : F 1 = c := (hF (rationalCheck 0)).trans h1
  have hsub : ‖‖f‖ • (1 : C(Details,ℝ)) - f‖ ≤ ‖f‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => ?_
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
      smul_eq_mul,mul_one,Real.norm_eq_abs]
    have hx : 0 ≤ f x := hf x
    have hu := (le_abs_self (f x)).trans (f.norm_coe_le_norm x)
    exact abs_le.mpr ⟨by linarith [norm_nonneg f],by linarith⟩
  have he := (hB (‖f‖ • (1 : C(Details,ℝ)) - f)).trans (mul_le_mul_of_nonneg_left hsub hc)
  rw [map_sub,map_smul,hconst,smul_eq_mul,Real.norm_eq_abs] at he
  nlinarith [le_abs_self (‖f‖ * c - F f)]

lemma riesz_representation (F : C(Details,ℝ) →L[ℝ] ℝ) (hp : ∀ f, 0 ≤ f → 0 ≤ F f) :
    ∃ ν : Measure Details, IsFiniteMeasure ν ∧
      ∀ f : C(Details,ℝ), (∫ z, f z ∂ν) = F f := by
  let L : CompactlySupportedContinuousMap Details ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun f => F f.toContinuousMap
      map_add' := fun f g => F.map_add f.toContinuousMap g.toContinuousMap
      map_smul' := fun c f => F.map_smul c f.toContinuousMap }
  let P := PositiveLinearMap.mk₀ L (fun f hf => hp f.toContinuousMap hf)
  refine ⟨RealRMK.rieszMeasure P,inferInstance,fun f => ?_⟩
  exact RealRMK.integral_rieszMeasure P ⟨f,HasCompactSupport.of_compactSpace _⟩

lemma rational_determine {μ ν : Measure Details} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : rationalTests, (∫ z, (f : C(Details,ℝ)) z ∂μ) =
        ∫ z, (f : C(Details,ℝ)) z ∂ν) : μ = ν := by
  have hu := (integral_lip μ (C := ⟨μ.real Set.univ,measureReal_nonneg⟩) le_rfl).continuous
  have hv := (integral_lip ν (C := ⟨ν.real Set.univ,measureReal_nonneg⟩) le_rfl).continuous
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact rational_dense.induction_on (p := fun g => (∫ z, g z ∂μ) = ∫ z, g z ∂ν)
    f.toContinuousMap (isClosed_eq hu hv) h

/-- Existence and uniqueness on one full measure event, without
calling the conditional kernel or assuming an intensity exists. -/
theorem conditional_riesz :
    ∀ᵐ ω ∂(π : Measure Process), ∃! ν : Measure Details, IsFiniteMeasure ν ∧
        ∀ f : rationalTests, (∫ z, (f : C(Details,ℝ)) z ∂ν) = evaluations π ω f := by
  filter_upwards [rational_functional π] with ω h
  obtain ⟨hc,L,hL,_,hb⟩ := h
  obtain ⟨F,_,he,hp⟩ := positive_extension L _ hc ((hL _).trans (at_one π ω)) hb
  obtain ⟨ν,hν,hr⟩ := riesz_representation F hp
  have eq (f : rationalTests) : (∫ z, (f : C(Details,ℝ)) z ∂ν) = evaluations π ω f :=
    (hr _).trans ((he f).trans (hL f))
  refine ⟨ν,⟨hν,eq⟩,fun μ hμ => ?_⟩
  have := hμ.1
  exact rational_determine fun f => (hμ.2 f).trans (eq f).symm

/-- The measurable representative used for the tower property is precisely
the measure just constructed on that common event. -/
theorem component_is_riesz :
    ∀ᵐ ω ∂(π : Measure Process), ∃ ν : Measure Details, ν = component π ω ∧
      IsFiniteMeasure ν ∧ (∀ f : rationalTests,
        (∫ z, (f : C(Details,ℝ)) z ∂ν) = evaluations π ω f) ∧
      ∀ μ : Measure Details, IsFiniteMeasure μ →
        (∀ f : rationalTests, (∫ z, (f : C(Details,ℝ)) z ∂μ) = evaluations π ω f) → μ = ν := by
  have hall : ∀ᵐ ω ∂(π : Measure Process), ∀ f : rationalTests,
      (∫ z, (f : C(Details,ℝ)) z ∂component π ω) = evaluations π ω f :=
    ae_all_iff.mpr fun f => (component_condExp (π := π) (f : C(Details,ℝ))).symm
  filter_upwards [conditional_riesz π,component_finite (π := π),hall] with ω h hc he
  obtain ⟨ν,hν,hu⟩ := h
  exact ⟨ν,(hu _ ⟨hc,he⟩).symm,hν.1,hν.2,fun μ hμ hh => hu μ ⟨hμ,hh⟩⟩

#print axioms component_is_riesz

end
end BLBC.Sweep.Local.AsWritten
