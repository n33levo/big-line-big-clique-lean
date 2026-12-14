import Manuscript.Hilbert

/-! §14. Joint smoothness as a function of (intercept,slope) with values
in the two-dimensional span in L². Gram recovery of the coordinates. -/
namespace BLBC.Sweep.Fields.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Second
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 2400

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {f w : Pt → Pt} {n : ℕ}

def moments (ξ : Measure ℝ) (F : Hilbert ξ) : Pt :=
  (∫ x, F x ∂ξ, ∫ x, x * F x ∂ξ)

theorem gram_recovery (hu : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    {F : Hilbert ξ} {p : Pt} (h : ∀ᵐ x ∂ξ, F x = line p x) :
    inverse ξ (moments ξ F) = p := by
  have h₁ : Integrable (fun x : ℝ => x) ξ := integrable_on_unit hu continuous_id
  have h₂ : Integrable (fun x : ℝ => x^2) ξ := integrable_on_unit hu (by fun_prop)
  have e : moments ξ F = linear ξ p := by
    ext
    · change (∫ x, F x ∂ξ) = p.1 + p.2 * meanX ξ
      rw [integral_congr_ae h]
      unfold line meanX
      rw [integral_add (integrable_const _) (h₁.const_mul _),integral_const,
        integral_const_mul,probReal_univ,one_smul]
    · change (∫ x, x * F x ∂ξ) = p.1 * meanX ξ + p.2 * momentXX ξ
      have e : ∀ᵐ x ∂ξ, x * F x = p.1*x + p.2*x^2 := by
        filter_upwards [h] with x hx
        rw [hx,line]
        ring
      rw [integral_congr_ae e,integral_add (h₁.const_mul _) (h₂.const_mul _),
        integral_const_mul,integral_const_mul]
      rfl
  rw [e,inverse_left (det_pos hu)]

theorem smooth_span (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) (n : ℕ) :
    ∃ (F : Pt → Hilbert ξ) (p : Pt → Pt), ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ p ∧
      ∀ z : Pt, z.1 ∈ inner n → z.2 ∈ slopes n →
        inverse ξ (moments ξ (F z)) = p z ∧
        ∀ᵐ x ∂ξ, F z x = moving w n x z.1 z.2 ∧ F z x = line (p z) x := by
  have hS := ready_ae hw hc
  have hu := hc.mono fun x hx => hx.1
  obtain ⟨v,hv⟩ := hS.exists
  obtain ⟨u,hU,hne⟩ := (hS.and (other v)).exists
  have hb : MemLp (fun x : ℝ => x) 2 ξ := MemLp.of_bound measurable_id.aestronglyMeasurable 1
    (hu.mono fun x hx => (Real.norm_eq_abs x).trans_le (abs_unit hx))
  let A := Lp.const 2 ξ (1:ℝ)
  let B := hb.toLp _
  have hA : ∀ᵐ x ∂ξ, A x = 1 := Lp.coeFn_const _ _ _
  have hB : ∀ᵐ x ∂ξ, B x = x := hb.coeFn_toLp
  let g := fun (x : ℝ) (z : Pt) => moving w n x z.1 z.2
  have sm (x : ℝ) (hx : Ready f w x) : ContDiff ℝ ∞ (g x) := by
    have hg := (hx.smooth n).comp (show ContDiff ℝ ∞ (fun z : Pt => z.1+z.2*x) by fun_prop)
    exact hg.snd.sub (contDiff_snd.mul hg.fst)
  let p : Pt → Pt := fun z => (intercept u v (g u z) (g v z), gradient u v (g u z) (g v z))
  have hp : ContDiff ℝ ∞ p :=
    (((contDiff_const.mul (sm u hU)).sub (contDiff_const.mul (sm v hv))).div_const _).prodMk
      (((sm v hv).sub (sm u hU)).div_const _)
  let F : Pt → Hilbert ξ := fun z => (p z).1 • A + (p z).2 • B
  have hF : ContDiff ℝ ∞ F := (hp.fst.smul contDiff_const).add (hp.snd.smul contDiff_const)
  refine ⟨F,p,hF,hp,fun z ha hd => ?_⟩
  have he : ∀ᵐ x ∂ξ, F z x = line (p z) x := by
    filter_upwards [hA,hB,Lp.coeFn_add ((p z).1 • A) ((p z).2 • B),
      Lp.coeFn_smul (p z).1 A,Lp.coeFn_smul (p z).2 B] with x h₁ h₂ h₃ h₄ h₅
    unfold F
    rw [h₃,Pi.add_apply,h₄,h₅,Pi.smul_apply,Pi.smul_apply,h₁,h₂,smul_eq_mul,
      smul_eq_mul,mul_one]
    rfl
  refine ⟨gram_recovery hu he,?_⟩
  filter_upwards [he,hS] with x hx h
  refine ⟨hx.trans ?_,hx⟩
  rw [line,mul_comm _ x]
  exact (interpolate hne (balanced h hU hv ha _ hd)).symm

end
end BLBC.Sweep.Fields.Manuscript
