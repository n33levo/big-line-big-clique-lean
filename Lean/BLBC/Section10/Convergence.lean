import BLBC.Section10.Smooth

/-!
# Almost everywhere convergence with a moving height cutoff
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

lemma inner_sub {k : ℕ} (h : y ∈ inner k) : y ∈ Strip (radius k) :=
  ⟨by linarith [h.1,radius_pos k],by linarith [h.2,radius_pos k]⟩

lemma compare_cutoffs {k : ℕ} (h : y ∈ inner k) (hle : radius n ≤ radius k)
    (w : Pt → Pt) (x : ℝ) :
    smooth w n x y = (weight n ⋆[lsmul ℝ ℝ,volume] trunc w k x) y := by
  rw [smooth_eq,convolution_def]
  apply integral_congr_ae
  filter_upwards with t
  change weight n t • trunc w n x (y-t) = weight n t • trunc w k x (y-t)
  by_cases ht : weight n t = 0
  · rw [ht,zero_smul,zero_smul]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (weight_radius ht)
  have h₃ : y-t ∈ Strip (radius n) :=
    ⟨by linarith [h.1,radius_pos n],by linarith [h.2,radius_pos n]⟩
  have h₄ : y-t ∈ Strip (radius k) :=
    ⟨by linarith [h.1,radius_pos k],by linarith [h.2,radius_pos k]⟩
  rw [trunc,trunc,Set.indicator_of_mem h₃,Set.indicator_of_mem h₄]

lemma Ready.converges (hx : Ready f w x) :
    ∀ᵐ y ∂unitVolume, Tendsto (fun n => Fields.smooth w n x y) atTop (𝓝 (w (x,y))) := by
  have hi (k : ℕ) :
      ∀ᵐ y ∂(volume : Measure ℝ), Tendsto
        (fun n => (weight n ⋆[lsmul ℝ ℝ,volume] trunc w k x) y) atTop (𝓝 (trunc w k x y)) := by
    apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := bump) (K := 2) radius_zero _ (hx.2 k).locallyIntegrable
    filter_upwards with n
    change radius n ≤ 2*(radius n/2)
    linarith
  rw [unitVolume,← Measure.restrict_congr_set Ioo_ae_eq_Icc,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_all_iff.mpr hi] with y hy h
  obtain ⟨k,hk⟩ := (eventually_inner h).exists
  have ht := hy k
  rw [show trunc w k x y = w (x,y) from Set.indicator_of_mem (inner_sub hk) _] at ht
  apply ht.congr'
  filter_upwards [radius_zero.eventually_lt_const (radius_pos k)] with n hn
  exact (compare_cutoffs hk hn.le w x).symm

end
end BLBC.Sweep.Fields

