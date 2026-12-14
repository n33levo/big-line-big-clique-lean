import Manuscript.SmoothSpan
/-! §14. Orthogonal tests under the vertical convolution. The two test
conditions are the integrals against 1 and x. Work with all integrable
tests, which include the Hilbert space on a probability space. -/
namespace BLBC.Sweep.Fields.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Second
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2600

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {f w : Pt → Pt} {n : ℕ} {a c : ℝ}

omit [NullSingletonClass ξ] in
lemma simultaneous_slices (hf : Measurable f) (hw : Measurable w)
    (hc : ∀ᵐ x ∂ξ, Column f w x) :
    ∀ᵐ c ∂(volume : Measure ℝ), ∀ᵐ x ∂ξ, Slice f w x c := by
  let ok := fun (p : Pt) (x : ℝ) => p ∈ domain →
    transverse p.2 (w (x,line p x)) = lineHeight (f p) x
  have hm : MeasurableSet {z : Pt × ℝ | ok z.1 z.2} := by
    have he : MeasurableSet {z : Pt × ℝ |
        transverse z.1.2 (w (z.2,line z.1 z.2)) = lineHeight (f z.1) z.2} := by
      simp only [transverse,line,lineHeight]
      apply measurableSet_eq_fun <;> fun_prop
    simp only [ok,imp_iff_not_or,Set.ofPred_or]
    exact (measurable_fst domain_open.measurableSet).compl.union he
  have h : ∀ᵐ p ∂(volume : Measure Pt), ∀ᵐ x ∂ξ, ok p x :=
    (Measure.ae_ae_comm (p := ok) hm).mpr (hc.mono fun _ h => h.2)
  rw [Measure.volume_eq_prod] at h
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)]
    with c hh
  have hm' : MeasurableSet {z : ℝ × ℝ | ok (z.1,c) z.2} :=
    (show Measurable (fun z : ℝ × ℝ => ((z.1,c),z.2)) by fun_prop) hm
  exact (Measure.ae_ae_comm (p := fun a x => ok (a,c) x) hm').mp hh

omit [NullSingletonClass ξ] in
lemma integral_test_zero {h U V : ℝ → ℝ}
    (hh : Integrable h ξ) (hx : Integrable (fun x => h x*x) ξ)
    (h₀ : (∫ x, h x ∂ξ) = 0) (h₁ : (∫ x, h x*x ∂ξ) = 0)
    (hu : Integrable U) (hv : Integrable V) :
    (∫ x, (∫ t, h x * U t + (h x*x) * V t) ∂ξ) = 0 := by
  have hi := (hh.mul_prod hu).add (hx.mul_prod hv)
  rw [integral_integral_swap (f := fun x t => h x * U t + (h x*x) * V t) hi]
  have he (t : ℝ) : (∫ x, h x * U t + (h x*x) * V t ∂ξ) = 0 := by
    rw [integral_add (hh.mul_const _) (hx.mul_const _),integral_mul_const,integral_mul_const,
      h₀,h₁,zero_mul,zero_mul,add_zero]
  simp only [he,integral_zero]

theorem orthogonal_convolution (hf : Measurable f) (hw : Measurable w)
    (hc : ∀ᵐ x ∂ξ, Column f w x) (ha : a ∈ inner n) :
    ∀ᵐ c ∂(volume : Measure ℝ), c ∈ slopes n →
      ∀ h : ℝ → ℝ, Integrable h ξ → (∫ x, h x ∂ξ) = 0 → (∫ x, h x*x ∂ξ) = 0 →
        (∫ x, h x * moving w n x a c ∂ξ) = 0 := by
  filter_upwards [simultaneous_slices hf hw hc] with c sc hd h hh h₀ h₁
  have hs := (ready_ae hw hc).and sc
  obtain ⟨u,hu,su⟩ := hs.exists
  obtain ⟨v,⟨hv,sv⟩,hne⟩ := (hs.and (other u)).exists
  let T := fun x => testing w n x a c
  let U := fun t => intercept u v (T u t) (T v t)
  let V := fun t => gradient u v (T u t) (T v t)
  have iu : Integrable (T u) := hu.testing_int _ _ _
  have iv : Integrable (T v) := hv.testing_int _ _ _
  have hU : Integrable U := ((iu.const_mul v).sub (iv.const_mul u)).div_const _
  have hV : Integrable V := (iv.sub iu).div_const _
  have hX : Integrable (fun x => h x*x) ξ := by
    apply hh.norm.mono' (hh.aestronglyMeasurable.mul measurable_id.aestronglyMeasurable)
    filter_upwards [hc] with x h'
    change ‖h x*x‖ ≤ ‖h x‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_unit h'.1)
  rw [← integral_test_zero hh hX h₀ h₁ hU hV]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [← hx.1.integral_test,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [test_eq hx.1.1.1 ha hd hx.2,test_eq hu.1.1 ha hd su,
      test_eq hv.1.1 ha hd sv] with t ex eu ev
  change h x * T x t = h x * U t + _ * V t
  have e : (v-u)*T x t = (v-x)*T u t + (x-u)*T v t := by
    unfold T
    rw [ex,eu,ev]
    unfold lineHeight
    ring
  have h' : T x t = U t + x * V t :=
    interpolate (G := fun z k => T z k) hne.symm (c := t) e
  rw [h']
  ring

end
end BLBC.Sweep.Fields.Manuscript
