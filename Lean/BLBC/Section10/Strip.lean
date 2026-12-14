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

lemma BoundedAt.mono {N : ℝ} (h : BoundedAt w r M x) (he : M ≤ N) : BoundedAt w r N x :=
  Filter.Eventually.mono h (fun _ hy h' => (hy h').trans he)

theorem strip_bound [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) (hr : 0 < r) (hr' : 2*r ≤ 1) :
    ∃ M : ℝ, ∀ x, Column f w x → BoundedAt w r M x := by
  obtain ⟨u,v,t,d,hu,hv,ht,hd,huv,hut,hvt⟩ := witnesses hc
  obtain ⟨A,hA⟩ := bound_from_pair hw hu hv hd (by linarith) hr hr'
  obtain ⟨B,hB⟩ := bound_from_pair hw hu ht hd (by linarith) hr hr'
  obtain ⟨C,hC⟩ := bound_from_pair hw hv ht hd (by linarith) hr hr'
  refine ⟨max A (max B C),?_⟩
  intro x hx
  by_cases h₁ : d ≤ |u-x|
  · by_cases h₂ : d ≤ |v-x|
    · exact (hA x hx h₁ h₂).mono (le_max_left _ _)
    exact (hB x hx h₁ (far_away hvt h₂)).mono ((le_max_left _ _).trans (le_max_right _ _))
  exact (hC x hx (far_away huv h₁) (far_away hut h₁)).mono
    ((le_max_right _ _).trans (le_max_right _ _))

lemma strip_ae [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) (hr : 0 < r) (hr' : 2*r ≤ 1) :
    ∃ M : ℝ, ∀ᵐ z ∂ξ.prod (volume.restrict (Strip r)), ‖w z‖ ≤ M := by
  obtain ⟨M,hM⟩ := strip_bound hw hc hr hr'
  refine ⟨M,(Measure.ae_prod_iff_ae_ae (measurableSet_le hw.norm measurable_const)).mpr ?_⟩
  filter_upwards [hc] with x hx
  exact (ae_restrict_iff' measurableSet_Icc).mpr (hM x hx)

lemma interior_radius (hy : y ∈ Ioo (0:ℝ) 1) :
    ∃ r : ℝ, 0 < r ∧ 2*r ≤ 1 ∧ 5*r < y ∧ y < 1-5*r := by
  have hh := lt_min hy.1 (sub_pos.mpr hy.2)
  have hl := min_le_left y (1-y)
  have hr := min_le_right y (1-y)
  exact ⟨min y (1-y)/6,by linarith,by linarith,by linarith,by linarith⟩

end
end BLBC.Sweep.Fields

