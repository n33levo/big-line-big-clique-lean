import BLBC.Section9.TransferLaw

/-!
# Measurable coefficients obtained by interpolation of iid samples
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

open ProbabilityTheory

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {Q : Set Pt} {π : ProbabilityMeasure Process}

def fit (z : Pt × Pt) := through z.1.1 z.2.1 z.1.2 z.2.2

def coefficients (ξ : Measure ℝ) (κ : VelocityKernel) (p : Pt) : Pt :=
  ∫ z, fit z ∂(original ξ κ p).prod (original ξ κ p)

def Fits (ξ : Measure ℝ) (κ : VelocityKernel) (p : Pt) :=
  ∀ᵐ z ∂original ξ κ p, z.2 = lineHeight (coefficients ξ κ p) z.1

def projKernel (ξ : Measure ℝ) [IsProbabilityMeasure ξ]
    (κ : VelocityKernel) [IsMarkovKernel κ] : VelocityKernel :=
  ⟨original ξ κ,original_meas ξ κ⟩

instance : IsMarkovKernel (projKernel ξ κ) :=
  ⟨fun p => (inferInstance : IsProbabilityMeasure (original ξ κ p))⟩

lemma coefficients_meas (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (κ : VelocityKernel)
    [IsMarkovKernel κ] : Measurable (coefficients ξ κ) := by
  have hf : Measurable fit := by unfold fit through; fun_prop
  have h := StronglyMeasurable.integral_kernel (κ := projKernel ξ κ ×ₖ projKernel ξ κ)
    hf.stronglyMeasurable
  simp_rw [Kernel.prod_apply] at h
  exact h.measurable

lemma measurable_kernel_ae {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {k : Kernel X Y} [IsSFiniteKernel k] {P : X → Y → Prop}
    (hp : MeasurableSet {z : X × Y | P z.1 z.2}) : MeasurableSet {x | ∀ᵐ y ∂k x, P x y} := by
  simp_rw [ae_iff]
  exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ := k) hp.compl)
    measurable_const

lemma fits_meas (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (κ : VelocityKernel)
    [IsMarkovKernel κ] : MeasurableSet {p | Fits ξ κ p} := by
  apply measurable_kernel_ae (k := projKernel ξ κ)
    (P := fun p z => z.2 = lineHeight (coefficients ξ κ p) z.1)
  exact measurableSet_eq_fun measurable_snd.snd
    ((((coefficients_meas ξ κ).comp measurable_fst).fst.mul measurable_snd.fst).add
      ((coefficients_meas ξ κ).comp measurable_fst).snd)

lemma on_model (ξ : Measure ℝ) (a : Pt) :
    ∀ᵐ z ∂model ξ a, z.2 = lineHeight a z.1 := by
  exact (ae_map_iff (graphOf_meas a).aemeasurable
    (measurableSet_eq_fun measurable_snd (by unfold lineHeight; fun_prop))).mpr
      (ae_of_all _ (fun _ => rfl))

omit [IsMarkovKernel κ] in
lemma fits_of_model {p a : Pt} (he : original ξ κ p = model ξ a) : Fits ξ κ p := by
  have hm := on_model ξ a
  have hf : fit =ᵐ[(model ξ a).prod (model ξ a)] fun _ => a := by
    filter_upwards [independent_x (model_fst ξ a),Measure.quasiMeasurePreserving_fst.ae hm,
      Measure.quasiMeasurePreserving_snd.ae hm] with z h h₁ h₂
    have hd := sub_ne_zero.mpr h.symm
    unfold fit
    rw [h₁,h₂]
    ext <;> simp only [through,lineHeight] <;> field_simp <;> ring
  have hc : coefficients ξ κ p = a := by
    rw [coefficients,he,integral_congr_ae hf]
    simp
  unfold Fits
  rwa [hc,he]

end
end BLBC.Sweep.Layers

