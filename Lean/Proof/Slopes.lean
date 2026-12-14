import Proof.Bounded

/-! Page 30. Choose the point mass with the same bounded-coordinate
formula. The two slopes come from the open interval about zero. -/
namespace BLBC.AsWritten
open MeasureTheory ProbabilityTheory Filter Topology Set Classical Matrix
open Sweep Sweep.Second Sweep.Layers Sweep.Fields
open BLBC.Manuscript (Eq121 dirac_of_constant)
noncomputable section
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 3200

variable {ξ : Measure ℝ} {κ : VelocityKernel} [IsMarkovKernel κ]
  {f w : Pt → Pt} {x y a b c : ℝ}


lemma two_slopes (hy : y ∈ Ioo (0:ℝ) 1)
    (h : ∀ᵐ c ∂(volume : Measure ℝ), KernelEq κ f x (Parameter x y c)) :
    ∀ᵐ w ∂κ (x,y), w = speed κ (x,y) := by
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
  have eq : speed κ (x,y) = v := select_const (f := id) he
  rw [eq]
  exact he

def IsPoint (κ : VelocityKernel) (x : ℝ) :=
  ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Ioo (0:ℝ) 1 → ∀ᵐ w ∂κ (x,y), w = speed κ (x,y)


lemma point_column (hx : x ∈ Icc (0:ℝ) 1)
    (h : ∀ᵐ p ∂(volume : Measure Pt), KernelEq κ f x p) :
    IsPoint κ x ∧ Column f (speed κ) x := by
  have hm : IsPoint κ x := by
    filter_upwards [height_ae x h] with y hy
    exact fun h' => AsWritten.two_slopes h' hy
  refine ⟨hm,hx,?_⟩
  filter_upwards [h,line_ae x hm] with p hp hm'
  intro hd
  obtain ⟨u,hu,he⟩ := ((hp hd).and (hm' (hd x hx))).exists
  rwa [← he]

theorem deterministic [IsProbabilityMeasure ξ] (hx : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (hf : Measurable f) (ha : AffineLaw ξ κ f) :
    (∀ᵐ z ∂(ξ.prod unitVolume) ⊗ₘ κ, z.2 = speed κ z.1) ∧
    ∀ᵐ x ∂ξ, Column f (speed κ) x := by
  have hc : ∀ᵐ x ∂ξ, IsPoint κ x ∧ Column f (speed κ) x := by
    filter_upwards [hx,kernel_columns hf ha] with x h h'
    exact AsWritten.point_column h h'
  refine ⟨?_,hc.mono fun _ h => h.2⟩
  apply (Measure.ae_compProd_iff (κ := κ) (p := fun z => z.2 = speed κ z.1) (measurableSet_eq_fun measurable_snd
    ((speed_meas κ).comp measurable_fst))).mpr
  apply (Measure.ae_prod_iff_ae_ae (measurable_kernel_ae (k := κ)
    (P := fun x w => w = speed κ x)
    (measurableSet_eq_fun measurable_snd ((speed_meas κ).comp measurable_fst)))).mpr
  filter_upwards [hc] with x h
  rw [unitVolume,← Measure.restrict_congr_set Ioo_ae_eq_Icc,ae_restrict_iff' measurableSet_Ioo]
  exact h.1


variable [IsProbabilityMeasure ξ] [NullSingletonClass ξ]

theorem lemma_14_1 (hx : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (he : Eq121 ξ κ) :
    ∃ w : Pt → Pt, Measurable w ∧
      (∀ᵐ z ∂ξ.prod (volume.restrict (Ioo (0:ℝ) 1)), κ z = Measure.dirac (w z)) ∧
      (∀ᵐ z ∂(ξ.prod unitVolume) ⊗ₘ κ, z.2 = w z.1) ∧
      Submission.eq_14_1 ξ w := by
  let f := slopes ξ κ
  have hf := slopes_meas ξ κ
  obtain ⟨hw,hc⟩ := AsWritten.deterministic hx hf (measurable_fit he)
  refine ⟨speed κ,speed_meas κ,?_,hw,fun p => (f p).2,fun p => (f p).1,?_,?_,?_⟩
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [Measure.ae_ae_of_ae_compProd hw] with z hz
    exact dirac_of_constant hz
  · exact hf.snd
  · exact hf.fst
  · have h := simultaneous_slices_for_field hf (speed_meas κ) hc
    apply (ae_restrict_iff' domain_open.measurableSet).mpr
    filter_upwards [h] with p hp hd
    filter_upwards [hp] with x hx'
    exact (hx' hd).trans (add_comm _ _)
where
  simultaneous_slices_for_field {g w : Pt → Pt} (hg : Measurable g) (hw : Measurable w)
      (hc : ∀ᵐ x ∂ξ, Column g w x) :
      ∀ᵐ p ∂(volume : Measure Pt), ∀ᵐ x ∂ξ, p ∈ domain →
        transverse p.2 (w (x,line p x)) = lineHeight (g p) x := by
    let ok := fun (p : Pt) (x : ℝ) => p ∈ domain →
      transverse p.2 (w (x,line p x)) = lineHeight (g p) x
    have hm : MeasurableSet {z : Pt × ℝ | ok z.1 z.2} := by
      have hu : MeasurableSet {z : Pt × ℝ |
          transverse z.1.2 (w (z.2,line z.1 z.2)) = lineHeight (g z.1) z.2} := by
        simp only [transverse,line,lineHeight]
        apply measurableSet_eq_fun <;> fun_prop
      simp only [ok,imp_iff_not_or,Set.ofPred_or]
      exact (measurable_fst domain_open.measurableSet).compl.union hu
    exact (Measure.ae_ae_comm (p := ok) hm).mpr (hc.mono fun _ h => h.2)


end
end BLBC.AsWritten
