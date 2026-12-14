import BLBC.Section10.Bounds
import BLBC.Section10.Tails

/-!
# Interior bounds from two separated witness columns
-/
namespace BLBC.Sweep.Fields
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Layers Second ProbabilityTheory

variable {ξ : Measure ℝ} {f w : Pt → Pt} {x y u v a b c d r M : ℝ}

def AtHeight (f w : Pt → Pt) (x y u c : ℝ) :=
  Parameter x y c ∈ domain →
    transverse c (w (u,y+c*(u-x))) = lineHeight (f (Parameter x y c)) u

lemma Column.at_height (hu : Column f w u) (x : ℝ) :
    ∀ᵐ y ∂(volume : Measure ℝ), ∀ᵐ c ∂(volume : Measure ℝ), AtHeight f w x y u c := by
  filter_upwards [height_ae x hu.2] with y hy
  filter_upwards [hy] with c hc
  rw [line_at] at hc
  exact hc

lemma witness_value (hu : u ∈ Icc (0:ℝ) 1) (he : AtHeight f w x y u c)
    (hp : Parameter x y c ∈ domain) (hc : |c| ≤ 1) (hb : c ∉ badSlopes w x y u M) :
    |lineHeight (f (Parameter x y c)) u| ≤ 2*M := by
  rw [← he hp]
  apply transverse_bound _ hc
  have h := Ioo_subset_Icc_self (hp u hu)
  rw [line_at] at h
  exact le_of_not_gt fun hh => hb ⟨h,hh⟩

def BoundedAt (w : Pt → Pt) (r M x : ℝ) :=
  ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Strip r → ‖w (x,y)‖ ≤ M


end
end BLBC.Sweep.Fields
