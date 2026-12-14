import BLBC.Section10.PairBound

/-!
# Essential boundedness on every interior strip
-/
namespace BLBC.Sweep.Fields
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Layers Second ProbabilityTheory

variable {ξ : Measure ℝ} {f w : Pt → Pt} {x y u v a b c d r M : ℝ}

lemma other [NullSingletonClass ξ] (a : ℝ) : ∀ᵐ x ∂ξ, x ≠ a :=
  measure_eq_zero_iff_ae_notMem.mp (measure_singleton a)

lemma witnesses [IsProbabilityMeasure ξ] [NullSingletonClass ξ] {P : ℝ → Prop}
    (hp : ∀ᵐ x ∂ξ, P x) :
    ∃ u v t d : ℝ, P u ∧ P v ∧ P t ∧ 0 < d ∧
      2*d ≤ |u-v| ∧ 2*d ≤ |u-t| ∧ 2*d ≤ |v-t| := by
  obtain ⟨t,ht⟩ := hp.exists
  obtain ⟨v,hv,hvt⟩ := (hp.and (other t)).exists
  obtain ⟨u,hu,huv,hut⟩ := (hp.and ((other v).and (other t))).exists
  let D := min |u-v| (min |u-t| |v-t|)
  have h : 0 < D := lt_min (abs_pos.mpr (sub_ne_zero.mpr huv))
    (lt_min (abs_pos.mpr (sub_ne_zero.mpr hut)) (abs_pos.mpr (sub_ne_zero.mpr hvt)))
  refine ⟨u,v,t,D/2,hu,hv,ht,half_pos h,?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

lemma far_away (h : 2*d ≤ |u-v|) (hx : ¬ d ≤ |u-x|) : d ≤ |v-x| := by
  have ht := abs_sub_le u x v
  rw [abs_sub_comm x v] at ht
  linarith


end
end BLBC.Sweep.Fields
