import BLBC.Section10.Test

/-!
# Affine dependence survives smoothing for all sufficiently small slopes
-/
namespace BLBC.Sweep.Fields
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Layers Second ProbabilityTheory

open ContinuousLinearMap
open scoped Convolution ContDiff
variable {ξ : Measure ℝ} {f w : Pt → Pt} {x y u v a b c d r M : ℝ}
variable {n : ℕ}

lemma slice_balance (hx : Ready f w x) (hu : Ready f w u) (hv : Ready f w v)
    (ha : a ∈ inner n) (hc : c ∈ slopes n)
    (sx : Slice f w x c) (su : Slice f w u c) (sv : Slice f w v c) :
    (v-u)*moving w n x a c =
      (v-x)*moving w n u a c + (x-u)*moving w n v a c := by
  rw [← hx.integral_test,← hu.integral_test,← hv.integral_test,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul,← integral_add
      ((hu.testing_int n a c).const_mul (v-x)) ((hv.testing_int n a c).const_mul (x-u))]
  apply integral_congr_ae
  filter_upwards [test_eq hx.1.1 ha hc sx,test_eq hu.1.1 ha hc su,test_eq hv.1.1 ha hc sv]
    with t h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  unfold lineHeight
  ring

def Balance (u v x : ℝ) (G : ℝ → ℝ → ℝ) (c : ℝ) :=
  (v-u)*G x c = (v-x)*G u c + (x-u)*G v c

lemma balanced (hx : Ready f w x) (hu : Ready f w u) (hv : Ready f w v) (ha : a ∈ inner n) :
    ∀ c ∈ slopes n, Balance u v x (fun z => moving w n z a) c := by
  let L := fun c => (v-u)*moving w n x a c
  let R := fun c => (v-x)*moving w n u a c + (x-u)*moving w n v a c
  have h : L =ᵐ[volume.restrict (slopes n)] R := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hx.1.slice,hu.1.slice,hv.1.slice] with c sx su sv hc
    exact slice_balance hx hu hv ha hc sx su sv
  have hl : Continuous L := continuous_const.mul (hx.moving_cont n a)
  have hr : Continuous R := (continuous_const.mul (hu.moving_cont n a)).add
    (continuous_const.mul (hv.moving_cont n a))
  exact fun _ hc => Measure.eqOn_open_of_ae_eq h isOpen_Ioo hl.continuousOn hr.continuousOn hc

def intercept (u v s t : ℝ) := (v*s-u*t)/(v-u)
def gradient (u v s t : ℝ) := (t-s)/(v-u)

lemma interpolate {G : ℝ → ℝ → ℝ} (hne : u ≠ v) (h : Balance u v x G c) :
    G x c = intercept u v (G u c) (G v c) + x * gradient u v (G u c) (G v c) := by
  have hd := sub_ne_zero.mpr hne.symm
  unfold Balance at h
  unfold intercept gradient
  field_simp
  linarith

def Row := ℝ → ℝ → ℝ

def Respects (S : Set ℝ) (n : ℕ) (U V : Row) :=
  (∀ x ∈ S, ContDiff ℝ ∞ (U x) ∧ ContDiff ℝ ∞ (V x)) ∧
  ∀ u ∈ S, ∀ v ∈ S, ∀ x ∈ S, ∀ a ∈ inner n, ∀ c ∈ slopes n,
    Balance u v x (fun z t => V z (a+t*z)-t*U z (a+t*z)) c

def firstPart (w : Pt → Pt) (n : ℕ) : Row := fun x y => (smooth w n x y).1
def secondPart (w : Pt → Pt) (n : ℕ) : Row := fun x y => (smooth w n x y).2

lemma smooth_respects (f w : Pt → Pt) (n : ℕ) :
    Respects {x | Ready f w x} n (firstPart w n) (secondPart w n) :=
  ⟨fun _ hx => ⟨(Ready.smooth hx n).fst,(Ready.smooth hx n).snd⟩,
    fun _ hu _ hv _ hx _ ha => balanced hx hu hv ha⟩

end
end BLBC.Sweep.Fields

