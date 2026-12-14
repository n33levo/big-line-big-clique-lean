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

lemma bound_from_pair (hw : Measurable w) (hu : Column f w u) (hv : Column f w v)
    (hd : 0 < d) (hs : d ≤ |u-v|) (hr : 0 < r) (hr' : 2*r ≤ 1) :
    ∃ B : ℝ, ∀ x, Column f w x → d ≤ |u-x| → d ≤ |v-x| → BoundedAt w r B x := by
  obtain ⟨n,hn,hn'⟩ := ((tail_small hw u (show 0 < d*(r/4) by positivity)).and
    (tail_small hw v (show 0 < d*(r/4) by positivity))).exists
  let M := 2*(n:ℝ)+2*(2*(n:ℝ))/d
  refine ⟨M+2*M/r,?_⟩
  intro x hx h₁ h₂
  filter_upwards [hu.at_height x,hv.at_height x,hx.at_height x] with y hy hy' hy''
  intro hmem
  have haux (a b : ℝ) (hl : b-a = r) (ha : -(2*r) ≤ a) (hb : b ≤ 2*r) :
      ∃ c ∈ Ioo a b, |transverse c (w (x,y))| ≤ M := by
    obtain ⟨c,hc,⟨e,e',e''⟩,gu,gv⟩ := select_slope (hy.and (hy'.and hy'')) hr hl
      (bad_small hd h₁ hn y) (bad_small hd h₂ hn' y)
    have hcr := abs_le.mpr ⟨ha.trans hc.1.le,hc.2.le.trans hb⟩
    have hp := in_domain hx.1 hmem hr hcr
    have he := e'' hp
    simp only [sub_self,mul_zero,add_zero] at he
    refine ⟨c,hc,?_⟩
    rw [he]
    exact target_bound _ hd hs (sub_unit hx.1 hu.1)
      (witness_value hu.1 e hp (hcr.trans hr') gu)
      (witness_value hv.1 e' hp (hcr.trans hr') gv)
  obtain ⟨a,ha,hA⟩ := haux r (2*r) (by ring) (by linarith) le_rfl
  obtain ⟨b,hb,hB⟩ := haux (-(2*r)) (-r) (by ring) le_rfl (by linarith)
  have hs' : r ≤ |a-b| := (show r ≤ a-b by linarith [ha.1,hb.2]).trans (le_abs_self _)
  exact velocity_bound hr hs' (abs_le.mpr ⟨by linarith [ha.1],ha.2.le.trans hr'⟩) hA hB

end
end BLBC.Sweep.Fields

