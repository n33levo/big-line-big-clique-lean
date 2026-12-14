import BLBC.Section9.Slopes

/-!
# Estimating differences of weighted and geometric prefixes
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

variable {P : Finset Pt} {a b q : Pt}

lemma trueSum_eq (hx : InjOn Prod.fst (P : Set Pt)) (l : Pt) (f : ℝ → ℝ) :
    trueSum P l f = ∑ i ∈ P, indicatorAt l i * f i.1 := by
  simp only [trueSum,belowCut,sum_filter,X_true hx,indicator_def,ite_mul,one_mul,zero_mul]

lemma sum_bound (a b : Pt) {f : Pt → ℝ} (hf : ∀ k ∈ P, f k ∈ Icc (0:ℝ) 1) :
    |(∑ k ∈ P, indicatorAt a k * f k) - ∑ k ∈ P, indicatorAt b k * f k| ≤
      (changes P a b).card := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [changes,← sum_boole]
  refine sum_le_sum fun k hk => ?_
  rw [indicator_def,indicator_def]
  have hu := hf k hk
  split_ifs <;> simp_all only [one_mul,zero_mul,sub_zero,zero_sub,sub_self,abs_zero,abs_neg,
    abs_of_nonneg hu.1] <;> grind

lemma trueSum_bound (hx : InjOn Prod.fst (P : Set Pt)) (a b : Pt) (f : Probe) :
    |trueSum P a (probe f) - trueSum P b (probe f)| ≤ (changes P a b).card := by
  rw [trueSum_eq hx,trueSum_eq hx]
  exact sum_bound _ _ (fun k _ => probe_mem f k.1)

lemma foot_dist (hn : 0 < P.card) (hs : ∀ p ∈ P, p ∈ square) (a b q : Pt) :
    dist (zoom P.card (foot P a) q) (zoom P.card (foot P b) q) ≤ (changes P a b).card := by
  have hc : 0 < (P.card:ℝ) := by positivity
  rw [zoom,zoom,dist_smul₀,Real.norm_natCast,dist_sub_right,← le_div_iff₀' hc,
    Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  simp only [foot,point,← sub_div,abs_div,abs_of_pos hc]
  constructor
  · apply div_le_div_of_nonneg_right _ hc.le
    simpa using sum_bound (P := P) (f := fun _ => 1) a b (by simp)
  · exact div_le_div_of_nonneg_right (sum_bound _ _ (fun k hk => (hs k hk).1)) hc.le

lemma trueSum_mono (hx : InjOn Prod.fst (P : Set Pt)) {f : Probe}
    (h : ∀ x ∈ tsupport (⇑(probe f)), lineHeight a x ≤ lineHeight b x) :
    trueSum P a (probe f) ≤ trueSum P b (probe f) := by
  rw [trueSum_eq hx,trueSum_eq hx]
  refine sum_le_sum fun k _ => ?_
  by_cases hk : probe f k.1 = 0
  · simp [hk]
  have he := h _ (subset_tsupport _ hk)
  rw [indicator_def,indicator_def]
  have hn := (probe_mem f k.1).1
  split_ifs <;> simp only [one_mul,zero_mul] <;> linarith

lemma height_witness (hx : InjOn Prod.fst (P : Set Pt)) {f : Probe}
    (h : trueSum P a (probe f) < trueSum P b (probe f)) :
    ∃ x ∈ tsupport (⇑(probe f)), lineHeight a x < lineHeight b x := by
  by_contra! hn
  exact h.not_ge (trueSum_mono hx hn)

end
end BLBC.Sweep.Layers

