import BLBC.Section10.Smooth

/-!
# Passing the transverse equation through a scalar convolution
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

def Slice (f w : Pt → Pt) (x c : ℝ) :=
  ∀ᵐ a ∂(volume : Measure ℝ), (a,c) ∈ domain →
    transverse c (w (x,a+c*x)) = lineHeight (f (a,c)) x

lemma Column.slice (hx : Column f w x) : ∀ᵐ c ∂(volume : Measure ℝ), Slice f w x c := by
  have h := hx.2
  rw [Measure.volume_eq_prod] at h
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

def moving (w : Pt → Pt) (n : ℕ) (x a c : ℝ) :=
  transverse c (smooth w n x (a+c*x))
def testing (w : Pt → Pt) (n : ℕ) (x a c t : ℝ) :=
  transverse c (term w n x (a+c*x) t)

lemma Ready.moving_cont (hx : Ready f w x) (n : ℕ) (a : ℝ) :
    Continuous (moving w n x a) := by
  have h := (hx.smooth n).continuous
  unfold moving transverse
  fun_prop

lemma Ready.testing_int (hx : Ready f w x) (n : ℕ) (a c : ℝ) :
    Integrable (testing w n x a c) := by
  have h := hx.integrable n (a+c*x)
  exact h.snd.sub (h.fst.const_mul c)

lemma Ready.integral_test (hx : Ready f w x) (n : ℕ) (a c : ℝ) :
    (∫ t, testing w n x a c t) = moving w n x a c := by
  let L : Pt →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ - c • ContinuousLinearMap.fst ℝ ℝ ℝ
  exact L.integral_comp_comm (hx.integrable n (a+c*x))

lemma nearby_height (ha : a ∈ inner n) (hc : c ∈ slopes n)
    {t : ℝ} (ht : weight n t ≠ 0) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    a+c*z-t ∈ Strip (radius n) := by
  have h := product_bound (abs_unit hz) (abs_lt.mpr hc).le
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨ht₁,ht₂⟩ := abs_lt.mp (weight_radius ht)
  exact ⟨by linarith [ha.1],by linarith [ha.2]⟩

lemma test_eq (hx : x ∈ Icc (0:ℝ) 1) (ha : a ∈ inner n) (hc : c ∈ slopes n)
    (hs : Slice f w x c) :
    ∀ᵐ t ∂(volume : Measure ℝ), testing w n x a c t =
      weight n t * lineHeight (f (a-t,c)) x := by
  filter_upwards [(Measure.measurePreserving_sub_left volume a).quasiMeasurePreserving.ae hs]
    with t h
  unfold testing term
  by_cases ht : weight n t = 0
  · simp [ht,transverse]
  have hd : (a-t,c) ∈ domain := by
    intro z hz
    have hh := nearby_height ha hc ht hz
    simp only [line]
    exact ⟨by linarith [hh.1,radius_pos n],by linarith [hh.2,radius_pos n]⟩
  rw [trunc,Set.indicator_of_mem (nearby_height ha hc ht hx),← h hd]
  rw [show a+c*x-t = a-t+c*x by ring]
  simp only [transverse,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
  ring

end
end BLBC.Sweep.Fields

