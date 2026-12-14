import Manuscript.Orthogonal
import Manuscript.Exhaustion

/-! Page 32. In L²(ξ) the residual from projecting T on the span of
1 and x is itself an admissible orthogonal test. -/
namespace BLBC.Sweep.Fields.Paper
open Classical MeasureTheory Filter Topology Set Metric Second Manuscript
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 3200
variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {f w : Pt → Pt} {n : ℕ} {a c : ℝ}


theorem project (hx : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) {T : ℝ → ℝ} (hT : MemLp T 2 ξ)
    (ho : ∀ h : ℝ → ℝ, Integrable h ξ → (∫ x, h x ∂ξ) = 0 → (∫ x, h x*x ∂ξ) = 0 →
      (∫ x, h x * T x ∂ξ) = 0) :
    ∃ p, ∀ᵐ x ∂ξ, T x = line p x := by
  let m := (∫ x, T x ∂ξ,∫ x, T x * x ∂ξ)
  let p := inverse ξ m
  have e : linear ξ p = m := inverse_right (det_pos hx) _
  have hX : MemLp (fun x : ℝ => x) 2 ξ := MemLp.of_bound measurable_id.aestronglyMeasurable 1
    (hx.mono fun x h => (Real.norm_eq_abs x).trans_le (abs_unit h))
  have h1 := hX.integrable (by norm_num)
  have h2 : Integrable (fun x : ℝ => x^2) ξ := integrable_on_unit hx (by fun_prop)
  have hl : MemLp (line p) 2 ξ := (memLp_const p.1).add (hX.const_mul p.2)
  let r := T - line p
  have hr : MemLp r 2 ξ := hT.sub hl
  have hi := hr.integrable (by norm_num)
  have h₀ : (∫ x, r x ∂ξ) = 0 := by
    unfold r
    rw [integral_sub' (hT.integrable (by norm_num)) (hl.integrable (by norm_num))]
    unfold line
    rw [integral_add (integrable_const _) (h1.const_mul _),integral_const,
      integral_const_mul,probReal_univ,one_smul]
    exact sub_eq_zero.mpr (congrArg Prod.fst e).symm
  have h₁ : (∫ x, r x*x ∂ξ) = 0 := by
    have hv (x) : r x*x = T x*x - (p.1*x+p.2*x^2) := by simp [r,line]; ring
    have ht : Integrable (fun x => T x*x) ξ := hT.integrable_mul hX
    simp_rw [hv]
    rw [integral_sub (g := fun x => p.1*x+p.2*x^2) ht ((h1.const_mul _).add (h2.const_mul _)),
      integral_add (h1.const_mul _) (h2.const_mul _),integral_const_mul,integral_const_mul]
    exact sub_eq_zero.mpr (congrArg Prod.snd e).symm
  have hzero : (∫ x, r x*r x ∂ξ) = 0 := by
    have hv (x) : r x*r x = r x*T x - (r x*p.1+(r x*x)*p.2) := by simp [r,line]; ring
    have ht : Integrable (fun x => r x*T x) ξ := hr.integrable_mul hT
    have he : Integrable (fun x => r x*x) ξ := hr.integrable_mul hX
    simp_rw [hv]
    rw [integral_sub (g := fun x => r x*p.1+(r x*x)*p.2) ht ((hi.mul_const _).add (he.mul_const _)),
      integral_add (hi.mul_const _) (he.mul_const _),integral_mul_const,integral_mul_const,
      h₀,h₁,ho r hi h₀ h₁]
    ring
  have hz : (fun x => r x*r x) =ᵐ[ξ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (r x))
      (hr.integrable_mul hr)).mp hzero
  refine ⟨p,?_⟩
  filter_upwards [hz] with x h
  exact sub_eq_zero.mp (mul_self_eq_zero.mp h)

lemma smoothed_meas (hw : Measurable w) (n : ℕ) (a c : ℝ) :
    Measurable (fun x => moving w n x a c) := by
  let g := fun z : Pt => a+c*z.1-z.2
  have hg : Measurable g := by unfold g; fun_prop
  have hh : Measurable (fun z : Pt => term w n z.1 (a+c*z.1) z.2) := by
    have hw' : Measurable (weight n) :=
      ((bump n).contDiff_normed (n := ⊤)).continuous.measurable
    have h : Measurable ((g ⁻¹' Strip (radius n)).indicator (fun z => w (z.1,g z))) :=
      (hw.comp (measurable_fst.prodMk hg)).indicator (hg measurableSet_Icc)
    have he : (g ⁻¹' Strip (radius n)).indicator (fun z => w (z.1,g z)) =
        fun z => trunc w n z.1 (g z) := by
      ext z <;> simp [trunc,Set.indicator]
    rw [he] at h
    exact (hw'.comp measurable_snd).smul h
  have h : Measurable (fun x => smooth w n x (a+c*x)) :=
    (hh.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact h.snd.sub (measurable_const.mul h.fst)

theorem smoothed_L2 (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) (n : ℕ) (a c : ℝ) :
    MemLp (fun x => moving w n x a c) 2 ξ := by
  obtain ⟨M,hM⟩ := Manuscript.strip_bound hw hc (radius_pos n) (by linarith [radius_small n])
  let B := max M 0
  have hp : 0 ≤ B := le_max_right _ _
  refine MemLp.of_bound (smoothed_meas hw n a c).aestronglyMeasurable (B+‖c‖*B) ?_
  filter_upwards [hc] with x hx
  let y := a+c*x
  have hb : ‖smooth w n x y‖ ≤ B := by
    rw [smooth_eq]
    refine (norm_integral_le_of_norm_le ((bump n).integrable_normed.mul_const B) ?_).trans ?_
    · filter_upwards [(volume.measurePreserving_sub_left y).quasiMeasurePreserving.ae (hM x hx)]
        with t ht
      have h : ‖trunc w n x (y-t)‖ ≤ B := by
        by_cases h : y-t ∈ Strip (radius n)
        · rw [trunc,indicator_of_mem h]
          exact (ht h).trans (le_max_left M _)
        · rw [trunc,indicator_of_notMem h,norm_zero]; exact hp
      have hw' : 0 ≤ weight n t := (bump n).nonneg_normed t
      rw [term,norm_smul,Real.norm_eq_abs,abs_of_nonneg hw']
      exact mul_le_mul_of_nonneg_left h hw'
    · rw [integral_mul_const,ContDiffBump.integral_normed,one_mul]
  rw [Prod.norm_def,max_le_iff] at hb
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact add_le_add hb.2 (mul_le_mul_of_nonneg_left hb.1 (norm_nonneg _))

theorem ae_span (hf : Measurable f) (hw : Measurable w)
    (hc : ∀ᵐ x ∂ξ, Column f w x) (ha : a ∈ inner n) :
    ∀ᵐ c ∂(volume : Measure ℝ), c ∈ slopes n →
      ∃ p, ∀ᵐ x ∂ξ, moving w n x a c = line p x := by
  filter_upwards [orthogonal_convolution hf hw hc ha] with c h hd
  exact project (hc.mono fun _ h => h.1) (smoothed_L2 hw hc n a c) (h hd)

end
end BLBC.Sweep.Fields.Paper
