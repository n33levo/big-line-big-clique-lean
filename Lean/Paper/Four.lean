import Paper.Span
import Paper.Differentiation
/-! The four slope equations at zero on p. 32 as consequences of three
successive strong derivatives in L²(ξ). -/
namespace BLBC.Sweep.Fields.Paper
open Classical MeasureTheory Filter Topology Set Metric Second Manuscript
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 3200
variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {f w : Pt → Pt} {n : ℕ} {a c : ℝ}


def atZero (ξ : Measure ℝ) (G : Row) := ∃ p, ∀ᵐ x ∂ξ, G x 0 = line p x

theorem four (hf : Measurable f) (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x)
    (ha : a ∈ inner n) :
    let U := firstPart w n
    let V := secondPart w n
    atZero ξ (J0 U V a) ∧ atZero ξ (J1 U V a) ∧ atZero ξ (J2 U V a) ∧ atZero ξ (J3 U V a) := by
  let U := firstPart w n
  let V := secondPart w n
  have hS : ∀ᵐ x ∂ξ, Smooth (U x) ∧ Smooth (V x) :=
    (Manuscript.ready_ae hw hc).mono fun x hx => ⟨(hx.smooth n).fst,(hx.smooth n).snd⟩
  obtain ⟨T,p,hT,_,ht⟩ := Paper.smooth_span hf hw hc n
  have hb : MemLp (fun x : ℝ => x) 2 ξ := MemLp.of_bound measurable_id.aestronglyMeasurable 1
    (hc.mono fun x h => (Real.norm_eq_abs x).trans_le (abs_unit h.1))
  let A := Lp.const 2 ξ (1:ℝ)
  let B := hb.toLp _
  have hr := inject_rep (A := A) (B := B) (Lp.coeFn_const _ _ _) hb.coeFn_toLp
  let E := LinearMap.range (inject A B)
  have he : IsClosed (E : Set (Hilbert ξ)) := E.isClosed_of_finiteDimensional
  let F := fun c => T (a,c)
  have hF : ContDiff ℝ ∞ F := hT.comp (contDiff_const.prodMk contDiff_id)
  have h₀ (c) (hd : c ∈ slopes n) : F c ∈ E ∧ ∀ᵐ x ∂ξ, F c x = J0 U V a x c := by
    have hh := (ht (a,c) ha hd).2
    refine ⟨⟨p (a,c),Lp.ext ?_⟩,hh.mono fun _ h => h.1⟩
    filter_upwards [hr (p (a,c)),hh] with x hx h using hx.trans h.2.symm
  have h₁ := strong_derivative (H := J1 U V a) he hF h₀
    (hS.mono fun x h => first_d h.1 h.2 a)
  have hd := (contDiff_infty_iff_deriv.mp hF).2
  have h₂ := strong_derivative (H := J2 U V a) he hd h₁
    (hS.mono fun x h => second_d h.1 h.2 a)
  have h₃ := strong_derivative (H := J3 U V a) he (contDiff_infty_iff_deriv.mp hd).2 h₂
    (hS.mono fun x h => third_d h.1 h.2 a)
  have hz {G : Row} {X : Hilbert ξ} (h : X ∈ E ∧ ∀ᵐ x ∂ξ, X x = G x 0) : atZero ξ G := by
    obtain ⟨⟨q,rfl⟩,h⟩ := h
    refine ⟨q,?_⟩
    filter_upwards [h,hr q] with x hx hy using hx.symm.trans hy
  exact ⟨hz (h₀ 0 (in_slopes n)),hz (h₁ 0 (in_slopes n)),hz (h₂ 0 (in_slopes n)),
    hz (h₃ 0 (in_slopes n))⟩

end
end BLBC.Sweep.Fields.Paper
