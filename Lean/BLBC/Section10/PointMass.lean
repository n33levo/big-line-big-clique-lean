import BLBC.Section10.Shear

/-!
# Two transverse equations force a deterministic velocity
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

def velocity (κ : VelocityKernel) (p : Pt) : Pt := ∫ w, w ∂κ p

lemma velocity_meas (κ : VelocityKernel) : Measurable (velocity κ) :=
  (StronglyMeasurable.integral_kernel (κ := κ) (f := id) stronglyMeasurable_id).measurable

lemma transverse_unique {v w : Pt} (h : a ≠ b)
    (ha : transverse a v = transverse a w) (hb : transverse b v = transverse b w) : v = w := by
  unfold transverse at ha hb
  have he : v.1 = w.1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (a-b)*(v.1-w.1) = 0 by linarith)).resolve_left (sub_ne_zero.mpr h))
  rw [he] at ha
  exact Prod.ext he (by linarith)

lemma two_slopes (hy : y ∈ Ioo (0:ℝ) 1)
    (h : ∀ᵐ c ∂(volume : Measure ℝ), KernelEq κ f x (Parameter x y c)) :
    ∀ᵐ w ∂κ (x,y), w = velocity κ (x,y) := by
  let S := Parameter x y ⁻¹' domain
  have hs : S ∈ 𝓝 (0:ℝ) := by
    apply (domain_open.preimage (show Continuous (Parameter x y) by unfold Parameter; fun_prop)).mem_nhds
    intro z _
    simpa [line,Parameter] using hy
  have hp := (Measure.measure_pos_of_mem_nhds volume hs).ne'
  obtain ⟨a,ha,ha'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp (ae_restrict_of_ae h)
  obtain ⟨b,hb,hb',hne⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp
    (ae_restrict_of_ae (h.and (measure_eq_zero_iff_ae_notMem.mp (measure_singleton a))))
  have ht (c : ℝ) (hc : c ∈ S) (hc' : KernelEq κ f x (Parameter x y c)) :
      ∀ᵐ w ∂κ (x,y), transverse c w = lineHeight (f (Parameter x y c)) x := by
    have he : line (Parameter x y c) x = y := sub_add_cancel _ _
    have hh := hc' hc
    rw [he] at hh
    exact hh
  have hh := (ht a ha ha').and (ht b hb hb')
  obtain ⟨v,ha'',hb''⟩ := hh.exists
  have he : (fun w => w) =ᵐ[κ (x,y)] (fun _ => v) := by
    filter_upwards [hh] with w hw
    exact transverse_unique (show b ≠ a from hne) (hw.2.trans hb''.symm) (hw.1.trans ha''.symm)
  unfold velocity
  rw [integral_congr_ae he]
  simp
  exact he

def PointMass (κ : VelocityKernel) (x : ℝ) :=
  ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Ioo (0:ℝ) 1 → ∀ᵐ w ∂κ (x,y), w = velocity κ (x,y)

def Column (f w : Pt → Pt) (x : ℝ) :=
  x ∈ Icc (0:ℝ) 1 ∧
  ∀ᵐ p ∂(volume : Measure Pt), p ∈ domain →
    transverse p.2 (w (x,line p x)) = lineHeight (f p) x

lemma point_column (hx : x ∈ Icc (0:ℝ) 1)
    (h : ∀ᵐ p ∂(volume : Measure Pt), KernelEq κ f x p) :
    PointMass κ x ∧ Column f (velocity κ) x := by
  have hm : PointMass κ x := by
    filter_upwards [height_ae x h] with y hy
    exact fun h' => two_slopes h' hy
  refine ⟨hm,hx,?_⟩
  filter_upwards [h,line_ae x hm] with p hp hm'
  intro hd
  obtain ⟨u,hu,he⟩ := ((hp hd).and (hm' (hd x hx))).exists
  rwa [← he]

theorem deterministic [IsProbabilityMeasure ξ] (hx : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (hf : Measurable f) (ha : AffineLaw ξ κ f) :
    (∀ᵐ z ∂(ξ.prod unitVolume) ⊗ₘ κ, z.2 = velocity κ z.1) ∧
    ∀ᵐ x ∂ξ, Column f (velocity κ) x := by
  have hc : ∀ᵐ x ∂ξ, PointMass κ x ∧ Column f (velocity κ) x := by
    filter_upwards [hx,kernel_columns hf ha] with x h h'
    exact point_column h h'
  refine ⟨?_,hc.mono fun _ h => h.2⟩
  apply (Measure.ae_compProd_iff (κ := κ) (p := fun z => z.2 = velocity κ z.1) (measurableSet_eq_fun measurable_snd
    ((velocity_meas κ).comp measurable_fst))).mpr
  apply (Measure.ae_prod_iff_ae_ae (measurable_kernel_ae (k := κ)
    (P := fun x w => w = velocity κ x)
    (measurableSet_eq_fun measurable_snd ((velocity_meas κ).comp measurable_fst)))).mpr
  filter_upwards [hc] with x h
  rw [unitVolume,← Measure.restrict_congr_set Ioo_ae_eq_Icc,ae_restrict_iff' measurableSet_Ioo]
  exact h.1

end
end BLBC.Sweep.Fields

