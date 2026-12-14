import BLBC.Section10.Jets

/-!
# Differentiating the two-coordinate representation in L² of the abscissas
-/
namespace BLBC.Sweep.Fields
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Layers Second ProbabilityTheory

open scoped ContDiff
variable {ξ : Measure ℝ} {S : Set ℝ} {U V G H : Row}
  {x u v a c y : ℝ} {n : ℕ}

abbrev Hilbert (ξ : Measure ℝ) := Lp ℝ 2 ξ

variable {A B : Hilbert ξ}

def curve (A B : Hilbert ξ) (u v : ℝ) (G : Row) (c : ℝ) : Hilbert ξ :=
  intercept u v (G u c) (G v c) • A + gradient u v (G u c) (G v c) • B

lemma curve_deriv (A B : Hilbert ξ) (hu : u ∈ S) (hv : v ∈ S) (hd : RowDeriv S G H) (c : ℝ) :
    HasDerivAt (curve A B u v G) (curve A B u v H c) c := by
  have h₁ := (((hd u hu c).const_mul v).sub ((hd v hv c).const_mul u)).div_const (v-u)
  have h₂ := ((hd v hv c).sub (hd u hu c)).div_const (v-u)
  exact (h₁.smul_const A).add (h₂.smul_const B)

def Represents (ξ : Measure ℝ) (n : ℕ) (F : ℝ → Hilbert ξ) (G : Row) :=
  ∀ c ∈ slopes n, ∀ᵐ x ∂ξ, F c x = G x c

lemma represents_curve (hA : ∀ᵐ x ∂ξ, A x = 1) (hB : ∀ᵐ x ∂ξ, B x = x)
    (hS : ∀ᵐ x ∂ξ, x ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v)
    (hg : LinearRows S n G) : Represents ξ n (curve A B u v G) G := by
  intro c hc
  let a := intercept u v (G u c) (G v c)
  let b := gradient u v (G u c) (G v c)
  filter_upwards [hA,hB,hS,Lp.coeFn_add (a • A) (b • B),Lp.coeFn_smul a A,Lp.coeFn_smul b B]
    with x ha hb hx hs he he'
  change (a • A + b • B) x = _
  rw [hs,Pi.add_apply,he,he',Pi.smul_apply,Pi.smul_apply,ha,hb,smul_eq_mul,smul_eq_mul,
    mul_one,mul_comm b x]
  exact (interpolate hne (hg u hu v hv x hx c hc)).symm

def InL2 (ξ : Measure ℝ) (n : ℕ) (U V : Row) (a : ℝ) :=
  ∃ F₀ F₁ F₂ F₃ : ℝ → Hilbert ξ,
    Represents ξ n F₀ (J0 U V a) ∧ Represents ξ n F₁ (J1 U V a) ∧
    Represents ξ n F₂ (J2 U V a) ∧ Represents ξ n F₃ (J3 U V a) ∧
    ∀ c ∈ slopes n, HasDerivAt F₀ (F₁ c) c ∧ HasDerivAt F₁ (F₂ c) c ∧
      HasDerivAt F₂ (F₃ c) c

theorem Respects.in_L2 [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (h : Respects S n U V) (hS : ∀ᵐ x ∂ξ, x ∈ S) (hunit : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (ha : a ∈ inner n) : InL2 ξ n U V a := by
  obtain ⟨v,hv⟩ := hS.exists
  obtain ⟨u,hu,hne⟩ := (hS.and (other v)).exists
  have hb : MemLp (fun x : ℝ => x) 2 ξ := MemLp.of_bound measurable_id.aestronglyMeasurable 1
    (hunit.mono fun x hx => (Real.norm_eq_abs x).trans_le (abs_unit hx))
  let A := Lp.const 2 ξ (1:ℝ)
  let B := hb.toLp _
  let C := curve A B u v
  have hh (G : Row) (hg : LinearRows S n G) : Represents ξ n (C G) G :=
    represents_curve (Lp.coeFn_const _ _ _) hb.coeFn_toLp hS hu hv hne hg
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h.jets ha
  refine ⟨_,_,_,_,hh _ h₀,hh _ h₁,hh _ h₂,hh _ h₃,fun c _ => ?_⟩
  exact ⟨curve_deriv A B hu hv (fun z hz => first_d (h.1 z hz).1 (h.1 z hz).2 _) c,
    curve_deriv A B hu hv (fun z hz => second_d (h.1 z hz).1 (h.1 z hz).2 _) c,
    curve_deriv A B hu hv (fun z hz => third_d (h.1 z hz).1 (h.1 z hz).2 _) c⟩

theorem smoothing_L2 [IsProbabilityMeasure ξ] [NullSingletonClass ξ] {f w : Pt → Pt}
    (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) (ha : a ∈ inner n) :
    InL2 ξ n (firstPart w n) (secondPart w n) a :=
  (smooth_respects f w n).in_L2 (ready_ae hw hc) (hc.mono fun _ h => h.1) ha

end
end BLBC.Sweep.Fields

