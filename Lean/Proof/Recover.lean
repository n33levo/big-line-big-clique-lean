import BLBC.Section8.InvariantGradient
import BLBC.Section8.Determination

/-! Recover the probability m by the operation in the last paragraph
of Lemma 11.3. No measurable choice of the three columns is used. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Second
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1200000


open Spatial
def recover (P : Measure Pt) : Measure ℝ :=
  ((symmetric P) Set.univ)⁻¹ • (symmetric P).fst

lemma recover_measurable : Measurable recover := by
  apply Measure.measurable_of_measurable_coe
  intro S hs
  simp only [recover,smul_apply,smul_eq_mul,Measure.fst_apply hs]
  exact ((Measure.measurable_coe MeasurableSet.univ).comp symmetric_meas).inv.mul
    ((Measure.measurable_coe (measurable_fst hs)).comp symmetric_meas)

theorem invariant_m (π : ProbabilityMeasure Process) :
    Measurable[invariant shift] (fun ω => recover (componentPairs π ω)) :=
  recover_measurable.comp ((Measure.measurable_map _ pairAbscissas_cont.measurable).comp
    (component_invariant π))

variable {P : Measure Pt} {μ : Measure ℝ} {c : ℝ≥0∞}

lemma recover_eq [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hp : c ≠ 0) (hf : c ≠ ∞) :
    recover (gapProduct μ c) = μ := by
  have he : (c • μ.prod μ).fst = c • μ := by
    rw [Measure.fst,Measure.map_smul _ measurable_fst.aemeasurable]
    exact congrArg (c • ·) (Measure.fst_prod (μ := μ) (ν := μ))
  rw [recover,symmetric_gap,he,smul_apply,smul_eq_mul,measure_univ,mul_one,
    smul_smul,ENNReal.inv_mul_cancel hp hf,one_smul]

lemma recover_support (ho : ∀ᵐ p ∂P, orderedEnds p) :
    ∀ᵐ x ∂recover P, x ∈ Icc (0:ℝ) 1 := by
  have h : ∀ᵐ p ∂divided P, orderedEnds p :=
    (withDensity_absolutelyContinuous _ _).ae_le ho
  apply Eventually.filter_mono (Measure.ae_smul_measure_le _)
  apply (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).mpr
  apply ae_add_measure_iff.mpr
  constructor
  · exact h.mono fun _ hp => ⟨hp.1.le,(hp.2.1.trans hp.2.2).le⟩
  · apply (ae_map_iff measurable_swap.aemeasurable (measurable_fst measurableSet_Icc)).mpr
    exact h.mono fun _ hp => ⟨(hp.1.trans hp.2.1).le,hp.2.2.le⟩

lemma determinant [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hx : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hc : c ≠ ∞)
    (h : (∫ p, p.2 - p.1 ∂gapProduct μ c) = 1) : c = intensityScale μ := by
  have e := bracket_product hx (continuous_const (y := (1:ℝ))) continuous_id c
  have hg : c.toReal * detA μ = 1 := by
    simp only [bracket,wedge,id_eq,one_mul,mul_one,integral_const,probReal_univ,
      one_smul] at e
    rw [← h]
    convert e.symm using 2
    simp only [detA,momentXX,meanX,sq]
  have ht : c.toReal = (detA μ)⁻¹ := by
    rw [← one_div,eq_div_iff (det_pos hx).ne']
    exact hg
  rw [intensityScale,← ht,ENNReal.ofReal_toReal hc]

def Identified (P : Measure Pt) : Prop :=
  IsProbabilityMeasure (recover P) ∧ NullSingletonClass (recover P) ∧
    (∀ᵐ x ∂recover P, x ∈ Icc (0:ℝ) 1) ∧
    P = gapProduct (recover P) (intensityScale (recover P))

theorem identify (ho : ∀ᵐ p ∂P, orderedEnds p)
    (hf : GapForm P) (hw : (∫ p, p.2 - p.1 ∂P) = 1) : Identified P := by
  obtain ⟨ν,d,hν,hd,hpos,he⟩ := hf
  let a := ν Set.univ
  have ht : a ≠ ∞ := measure_ne_top _ _
  have hp : a ≠ 0 := by
    intro hz
    have hn : ν = 0 := Measure.measure_univ_eq_zero.mp hz
    rw [he,hn] at hw
    simp [gapProduct] at hw
  let m := a⁻¹ • ν
  have hm : IsProbabilityMeasure m := by
    constructor
    exact ENNReal.inv_mul_cancel hp ht
  have hn : NullSingletonClass m := ⟨fun x => by simp [m]⟩
  have hv : ν = a • m := by unfold m; rw [smul_smul,ENNReal.mul_inv_cancel hp ht,one_smul]
  let b := ENNReal.ofReal d * (a*a)
  have hbt : b ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ht ht)
  have hbp : b ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr hpos).ne' (mul_ne_zero hp hp)
  have hg : P = gapProduct m b := by
    rw [he,hv,gapProduct,gapProduct,Measure.prod_smul_right,Measure.prod_smul_left,
      smul_smul,smul_smul,mul_assoc]
  have hr : recover P = m := by rw [hg,recover_eq hbp hbt]
  have h := recover_support ho
  rw [hr] at h
  rw [hg] at hw
  rw [Identified,hr]
  exact ⟨hm,hn,h,hg.trans (congrArg (gapProduct m) (determinant h hbt hw))⟩

end
end BLBC.Sweep.Local.AsWritten
