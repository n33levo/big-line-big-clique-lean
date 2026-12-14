import BLBC.Section10.PointMass

/-!
# Two affine evaluations bound the coefficients
-/
namespace BLBC.Sweep.Fields
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Layers Second ProbabilityTheory

variable {ξ : Measure ℝ} {f w : Pt → Pt} {x y u v a b c d r M : ℝ}

lemma product_bound {M x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ M) : |x*y| ≤ M := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans (by rwa [one_mul])

lemma abs_unit (hx : x ∈ Icc (0:ℝ) 1) : |x| ≤ 1 := (abs_of_nonneg hx.1).trans_le hx.2

lemma sub_unit (hu : u ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) : |u-x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hu.1,hx.2],by linarith [hu.2,hx.1]⟩

lemma transverse_bound {z : Pt} (hz : ‖z‖ ≤ M) (hc : |c| ≤ 1) :
    |transverse c z| ≤ 2*M := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hz
  exact (abs_sub _ _).trans ((add_le_add hz.2 (product_bound hc hz.1)).trans (by linarith))

lemma slope_bound (l : Pt) (hd : 0 < d) (hs : d ≤ |u-v|)
    (hu : |lineHeight l u| ≤ M) (hv : |lineHeight l v| ≤ M) :
    |l.1| ≤ 2*M/d := by
  rw [le_div_iff₀ hd]
  refine (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans ?_
  rw [← abs_mul,show l.1 * (u-v) = lineHeight l u - lineHeight l v by unfold lineHeight; ring]
  exact (abs_sub _ _).trans ((add_le_add hu hv).trans (by linarith))

lemma target_bound (l : Pt) (hd : 0 < d) (hs : d ≤ |u-v|) (hx : |x-u| ≤ 1)
    (hu : |lineHeight l u| ≤ M) (hv : |lineHeight l v| ≤ M) :
    |lineHeight l x| ≤ M + 2*M/d := by
  rw [show lineHeight l x = lineHeight l u + (x-u)*l.1 by unfold lineHeight; ring]
  exact (abs_add_le _ _).trans (add_le_add hu (product_bound hx (slope_bound l hd hs hu hv)))

lemma velocity_bound {z : Pt} (hr : 0 < r) (hs : r ≤ |a-b|) (ha : |a| ≤ 1)
    (hu : |transverse a z| ≤ M) (hv : |transverse b z| ≤ M) :
    ‖z‖ ≤ M + 2*M/r := by
  let l : Pt := (-z.1,z.2)
  have he (c : ℝ) : transverse c z = lineHeight l c := by
    simp only [l,lineHeight,transverse]
    ring
  have hm : 0 ≤ M := (abs_nonneg _).trans hu
  rw [he] at hu hv
  have ht := slope_bound l hr hs hu hv
  have ht' := target_bound l hr hs (show |0-a| ≤ 1 by simpa using ha) hu hv
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  constructor
  · simp only [l,abs_neg] at ht
    linarith
  simpa [l,lineHeight] using ht'

lemma line_at (x y c u : ℝ) : line (Parameter x y c) u = y+c*(u-x) := by
  unfold line Parameter
  dsimp
  ring

def Strip (r : ℝ) := Icc (3*r) (1-3*r)

lemma in_domain (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Strip r) (hr : 0 < r)
    (hc : |c| ≤ 2*r) : Parameter x y c ∈ domain := by
  intro u hu
  rw [line_at]
  have h := abs_le.mp (product_bound (sub_unit hu hx) hc)
  constructor <;> linarith [h.1,h.2,hy.1,hy.2]

end
end BLBC.Sweep.Fields

