import BLBC.Section9.Domain

/-!
# The height change of variables and the conditional transverse equations
-/
namespace BLBC.Sweep.Fields
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Layers Second ProbabilityTheory

variable {ξ : Measure ℝ} {κ : VelocityKernel} [IsMarkovKernel κ]
  {f w : Pt → Pt} {x y a b c : ℝ}

def shear (x : ℝ) (p : Pt) : Pt := (line p x,p.2)

lemma shear_ae (x : ℝ) {P : Pt → Prop} (h : ∀ᵐ p ∂(volume : Measure Pt), P p) :
    ∀ᵐ p ∂(volume : Measure Pt), P (shear x p) := by
  let _ : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let A := Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![(1:ℝ),x;0,1]
  have hA : shear x = ⇑A := by
    funext p
    unfold A
    rw [Matrix.toLin_finTwoProd_apply]
    ext <;> simp only [shear,line] <;> ring
  have hd : LinearMap.det A = 1 := by
    rw [LinearMap.det_toLin,Matrix.det_fin_two_of]
    ring
  rw [hA]
  apply ae_of_ae_map A.continuous_of_finiteDimensional.measurable.aemeasurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hd ▸ one_ne_zero : LinearMap.det A ≠ 0)]
  exact h.filter_mono (Measure.ae_smul_measure_le _)

lemma through_height (x : ℝ) (p : Pt) : line (shear (-x) p) x = p.1 := by
  simp [line,shear]

lemma line_ae (x : ℝ) {P : ℝ → Prop} (h : ∀ᵐ y ∂(volume : Measure ℝ), P y) :
    ∀ᵐ p ∂(volume : Measure Pt), P (line p x) := by
  apply shear_ae (P := fun p => P p.1) x
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_fst.ae h

def KernelEq (κ : VelocityKernel) (f : Pt → Pt) (x : ℝ) (p : Pt) : Prop :=
  p ∈ domain → ∀ᵐ w ∂κ (x,line p x), transverse p.2 w = lineHeight (f p) x

lemma kernel_ae {X : Type} [MeasurableSpace X] {g : X → Pt} (hg : Measurable g)
    {P : X → Pt → Prop} (hp : MeasurableSet {z : X × Pt | P z.1 z.2}) :
    MeasurableSet {x | ∀ᵐ w ∂κ (g x), P x w} :=
  measurable_kernel_ae (k := κ.comap g hg) hp

lemma kernel_eq_meas (κ : VelocityKernel) [IsMarkovKernel κ] (hf : Measurable f) :
    MeasurableSet {z : Pt × ℝ | KernelEq κ f z.2 z.1} := by
  have h : MeasurableSet {z : Pt × ℝ | ∀ᵐ w ∂κ (z.2,line z.1 z.2),
      transverse z.1.2 w = lineHeight (f z.1) z.2} := by
    apply kernel_ae (X := Pt × ℝ) (κ := κ) (g := fun z => (z.2,line z.1 z.2)) (by unfold line; fun_prop)
      (P := fun z w => transverse z.1.2 w = lineHeight (f z.1) z.2)
    simp only [transverse,lineHeight]
    apply measurableSet_eq_fun <;> fun_prop
  simp only [KernelEq,imp_iff_not_or,Set.ofPred_or]
  exact (measurable_fst domain_open.measurableSet).compl.union h

lemma kernel_columns [IsProbabilityMeasure ξ] (hf : Measurable f) (ha : AffineLaw ξ κ f) :
    ∀ᵐ x ∂ξ, ∀ᵐ p ∂(volume : Measure Pt), KernelEq κ f x p := by
  apply (Measure.ae_ae_comm (p := fun p x => KernelEq κ f x p) (kernel_eq_meas κ hf)).mp
  filter_upwards [ha] with p hp
  by_cases h : p ∈ domain
  · filter_upwards [hp h] with x hx
    exact fun _ => hx
  · exact ae_of_all _ (fun x h' => (h h').elim)

def Parameter (x y c : ℝ) : Pt := (y-c*x,c)

lemma height_ae (x : ℝ) {P : Pt → Prop} (h : ∀ᵐ p ∂(volume : Measure Pt), P p) :
    ∀ᵐ y ∂(volume : Measure ℝ), ∀ᵐ c ∂(volume : Measure ℝ), P (Parameter x y c) := by
  have h' := shear_ae (-x) h
  rw [Measure.volume_eq_prod] at h'
  have e (p : Pt) : shear (-x) p = Parameter x p.1 p.2 := by
    simp [shear,Parameter,line,sub_eq_add_neg]
  simp_rw [e] at h'
  exact Measure.ae_ae_of_ae_prod h'

end
end BLBC.Sweep.Fields
