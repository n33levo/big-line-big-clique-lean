import BLBC.Section10.PointMass

/-!
# Tail bounds on fixed columns and the exceptional slopes
-/
namespace BLBC.Sweep.Fields
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Layers Second ProbabilityTheory

variable {ξ : Measure ℝ} {f w : Pt → Pt} {x y u v a b c d r M : ℝ}

def large (w : Pt → Pt) (u M : ℝ) :=
  Icc (0:ℝ) 1 ∩ {z | M < ‖w (u,z)‖}


def badSlopes (w : Pt → Pt) (x y u M : ℝ) :=
  (fun c => y+c*(u-x)) ⁻¹' large w u M


lemma select_slope {P : ℝ → Prop} (hP : ∀ᵐ c ∂(volume : Measure ℝ), P c)
    {U V : Set ℝ} (hr : 0 < r) (hl : b-a = r)
    (hu : volume U ≤ ENNReal.ofReal (r/4)) (hv : volume V ≤ ENNReal.ofReal (r/4)) :
    ∃ c ∈ Ioo a b, P c ∧ c ∉ U ∧ c ∉ V := by
  by_contra hn
  have hsub : Ioo a b ≤ᵐ[volume] U ∪ V := by
    filter_upwards [hP] with c hc h
    by_contra h'
    exact hn ⟨c,h,hc,fun e => h' (.inl e),fun e => h' (.inr e)⟩
  have h := (measure_mono_ae hsub).trans ((measure_union_le U V).trans (add_le_add hu hv))
  rw [Real.volume_Ioo,hl,← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal (by positivity)] at he
  linarith

end
end BLBC.Sweep.Fields
