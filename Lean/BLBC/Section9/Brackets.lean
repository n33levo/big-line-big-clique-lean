import BLBC.Section9.PrefixSums

/-!
# Two opposite comparisons bound a joining line on both exterior rays
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

def Across (i j a b : Pt) := ∃ x y : ℝ, i.1 < x ∧ x < y ∧ y < j.1 ∧
  lineHeight b x < lineHeight a x ∧ lineHeight a y < lineHeight b y

def withinCuts (a b i : Pt) := lineHeight a i.1 < i.2 ∧ i.2 < lineHeight b i.1

variable {i j a b d e c : Pt} {r : ℝ}

lemma at_join (hij : i.1 < j.1) :
    lineHeight (joinLine i j).swap i.1 = i.2 ∧ lineHeight (joinLine i j).swap j.1 = j.2 := by
  have hh := (sub_pos.mpr hij).ne'
  simp only [lineHeight,joinLine,Prod.fst_swap,Prod.snd_swap]
  constructor <;> field_simp <;> ring

lemma inside_join (hij : i.1 < j.1) (hi : withinCuts a b i) (hj : withinCuts a b j)
    (hr : r ∈ Icc i.1 j.1) :
    lineHeight a r < lineHeight (joinLine i j).swap r ∧
      lineHeight (joinLine i j).swap r < lineHeight b r := by
  obtain ⟨h₁,h₂⟩ := at_join hij
  rcases hr.1.eq_or_lt with h|h
  · rw [← h,h₁]
    exact hi
  rcases hr.2.eq_or_lt with h'|h'
  · rw [h',h₂]
    exact hj
  exact ⟨between_heights h h' (hi.1.trans_eq h₁.symm) (hj.1.trans_eq h₂.symm),
    between_heights h h' (h₁.trans_lt hi.2) (h₂.trans_lt hj.2)⟩

lemma Across.left (h : Across i j a b) (hr : r < i.1) :
    lineHeight b r < lineHeight a r := by
  obtain ⟨x,y,hx,hy,_,h₁,h₂⟩ := h
  have h₃ := mul_nonneg (sub_nonneg.mpr (hr.trans hx).le) (sub_nonneg.mpr h₂.le)
  have h₄ := mul_pos (sub_pos.mpr (lt_trans (hr.trans hx) hy)) (sub_pos.mpr h₁)
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hy.le)
  unfold lineHeight at *
  linarith only [h₃,h₄]

lemma Across.right (h : Across i j a b) (hr : j.1 < r) :
    lineHeight a r < lineHeight b r := by
  obtain ⟨x,y,_,hy,hz,h₁,h₂⟩ := h
  have h₃ := mul_nonneg (sub_nonneg.mpr (hz.trans hr).le) (sub_nonneg.mpr h₁.le)
  have h₄ := mul_pos (sub_pos.mpr (hy.trans (hz.trans hr))) (sub_pos.mpr h₂)
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hy.le)
  unfold lineHeight at *
  linarith only [h₃,h₄]

lemma between_indicators {k : Pt} (h₁ : lineHeight a k.1 < lineHeight d k.1)
    (h₂ : lineHeight d k.1 < lineHeight b k.1) (ha : indicatorAt a k = indicatorAt c k)
    (hb : indicatorAt b k = indicatorAt c k) : indicatorAt d k = indicatorAt c k := by
  rw [indicator_def] at ha hb ⊢
  split_ifs at * <;> grind

theorem bracket_cover (P : Finset Pt) (c : Pt) (hij : i.1 < j.1)
    (hi : withinCuts a b i) (hj : withinCuts a b j)
    (hd : Across i j d (joinLine i j).swap) (he : Across i j (joinLine i j).swap e) :
    changes P (joinLine i j).swap c ⊆
      (changes P a c ∪ changes P b c) ∪ (changes P d c ∪ changes P e c) := by
  intro k hk
  obtain ⟨hk',hn⟩ := mem_filter.mp hk
  simp only [changes,Finset.mem_union,Finset.mem_filter,hk',true_and]
  by_contra! h
  apply hn
  rcases lt_or_ge k.1 i.1 with h₁|h₁
  · exact between_indicators (he.left h₁) (hd.left h₁) h.2.2 h.2.1
  rcases lt_or_ge j.1 k.1 with h₂|h₂
  · exact between_indicators (hd.right h₂) (he.right h₂) h.2.1 h.2.2
  have h₃ := inside_join hij hi hj (show k.1 ∈ Icc i.1 j.1 from ⟨h₁,h₂⟩)
  exact between_indicators h₃.1 h₃.2 h.1.1 h.1.2

end
end BLBC.Sweep.Layers

