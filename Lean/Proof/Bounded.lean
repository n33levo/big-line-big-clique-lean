import Manuscript.AffineLaw
import Mathlib.MeasureTheory.Function.SpecialFunctions.Arctan

/-! Page 30, Lemma 14.1. Use the two bounded coordinates for both
measurable choices. No velocity moment assumption is needed. -/
namespace BLBC.AsWritten
open MeasureTheory ProbabilityTheory Filter Topology Set Classical Matrix
open Sweep Sweep.Second Sweep.Layers Sweep.Fields
open BLBC.Manuscript (Eq121 dirac_of_constant)
noncomputable section
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 3200

def boundPair (z : Pt) : Pt := (Real.arctan z.1,Real.arctan z.2)
def unboundPair (z : Pt) : Pt := (Real.tan z.1,Real.tan z.2)

lemma unbound_meas : Measurable unboundPair := by
  have ht : Measurable Real.tan := by
    rw [show Real.tan = fun x => Real.sin x / Real.cos x by funext x; rw [Real.tan_eq_sin_div_cos]]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  exact (ht.comp measurable_fst).prodMk (ht.comp measurable_snd)

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def select (μ : Measure Y) (f : Y → Pt) := unboundPair (∫ z, boundPair (f z) ∂μ)

lemma select_meas (k : Kernel X Y) [IsSFiniteKernel k] {f : Y → Pt} (hf : Measurable f) :
    Measurable (fun x => select (k x) f) := by
  have h : Measurable (fun z => boundPair (f z)) := hf.fst.arctan.prodMk hf.snd.arctan
  exact unbound_meas.comp (StronglyMeasurable.integral_kernel (κ := k) h.stronglyMeasurable).measurable

lemma select_const {μ : Measure Y} [IsProbabilityMeasure μ] {f : Y → Pt} {a : Pt}
    (he : f =ᵐ[μ] fun _ => a) : select μ f = a := by
  have h : (fun z => boundPair (f z)) =ᵐ[μ] (fun _ => boundPair a) :=
    he.mono fun _ h => congrArg _ h
  rw [select,integral_congr_ae h]
  simp [boundPair,unboundPair,Real.tan_arctan]

def slopes (ξ : Measure ℝ) (κ : VelocityKernel) (p : Pt) :=
  select ((original ξ κ p).prod (original ξ κ p)) fit

lemma slopes_meas (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (κ : VelocityKernel)
    [IsMarkovKernel κ] : Measurable (slopes ξ κ) := by
  have hf : Measurable fit := by unfold fit through; fun_prop
  have h := select_meas (projKernel ξ κ ×ₖ projKernel ξ κ) hf
  simp_rw [Kernel.prod_apply] at h
  exact h

def speed (κ : VelocityKernel) (p : Pt) := select (κ p) id
lemma speed_meas (κ : VelocityKernel) [IsMarkovKernel κ] : Measurable (speed κ) :=
  select_meas κ measurable_id

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ]


omit [IsMarkovKernel κ] in
lemma selected_line {p a : Pt} (he : original ξ κ p = model ξ a) :
    ∀ᵐ z ∂original ξ κ p, z.2 = lineHeight (slopes ξ κ p) z.1 := by
  have hm := on_model ξ a
  have hf : fit =ᵐ[(model ξ a).prod (model ξ a)] fun _ => a := by
    filter_upwards [independent_x (model_fst ξ a),Measure.quasiMeasurePreserving_fst.ae hm,
      Measure.quasiMeasurePreserving_snd.ae hm] with z h h₁ h₂
    have hd := sub_ne_zero.mpr h.symm
    unfold fit
    rw [h₁,h₂]
    ext <;> simp only [through,lineHeight] <;> field_simp <;> ring
  rw [slopes,he,select_const hf]
  exact hm

lemma measurable_fit (he : Eq121 ξ κ) : AffineLaw ξ κ (slopes ξ κ) := by
  filter_upwards [(ae_restrict_iff' domain_open.measurableSet).mp he] with p hp hd
  obtain ⟨α,β,h⟩ := hp hd
  let a := (β,α)
  have hm : original ξ κ p = model ξ a := by
    calc
      _ = (Λ ξ κ p).map (graphOf a ∘ Prod.fst) := by
        apply Measure.map_congr
        filter_upwards [h] with z hz
        exact Prod.ext rfl (hz.trans (add_comm _ _))
      _ = _ := by
        rw [← Measure.map_map (graphOf_meas a) measurable_fst,model]
        have hf : (Λ ξ κ p).map Prod.fst = ξ := Measure.fst_compProd _ _
        rw [hf]
  have hfit := selected_line hm
  have h' := ae_of_ae_map (project_meas p).aemeasurable hfit
  exact Measure.ae_ae_of_ae_compProd (μ := ξ) (κ := lineKernel κ p) h'


end
end BLBC.AsWritten
