import BLBC.Section9.SlotSigns

/-!
# Two reference endpoints determine a single affine function across intervals
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

variable {ξ : Measure ℝ} {x y z : ℝ}

lemma margin_below (hx : near ξ x) : ∃ l < x, 0 < ξ (Iio l) := by
  obtain ⟨t,ht,hs⟩ := Measure.nonempty_inter_support_of_pos (hx.1 (x-1) (by linarith))
  obtain ⟨l,hl,hl'⟩ := exists_between ht.2
  exact ⟨l,hl',(Measure.mem_support_iff_forall t).mp hs _ (gt_mem_nhds hl)⟩

lemma margin_above (hx : near ξ x) : ∃ r > x, 0 < ξ (Ioi r) := by
  obtain ⟨t,ht,hs⟩ := Measure.nonempty_inter_support_of_pos (hx.2 (x+1) (by linarith))
  obtain ⟨r,hr,hr'⟩ := exists_between ht.1
  exact ⟨r,hr,(Measure.mem_support_iff_forall t).mp hs _ (lt_mem_nhds hr')⟩

lemma common_interval (hx : near ξ x) (hy : near ξ y) (hz : near ξ z) (h : x < y) :
    ∃ l r, rich ξ l r ∧ x ∈ Ioo l r ∧ y ∈ Ioo l r ∧ z ∈ Ioo l r := by
  have h₁ : near ξ (min x z) := by rcases min_choice x z with e|e <;> rwa [e]
  have h₂ : near ξ (max y z) := by rcases max_choice y z with e|e <;> rwa [e]
  obtain ⟨l,hl,hl'⟩ := margin_below h₁
  obtain ⟨r,hr,hr'⟩ := margin_above h₂
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hl
  obtain ⟨hc,hd⟩ := max_lt_iff.mp hr
  exact ⟨l,r,⟨hl',(hx.2 r (h.trans hc)).trans_le (measure_mono (Ioo_subset_Ioo_left ha.le)),hr'⟩,
    ⟨ha,h.trans hc⟩,⟨ha.trans h,hc⟩,hb,hd⟩

def through (x y u v : ℝ) := ((v-u)/(y-x),u-(v-u)/(y-x)*x)

lemma two_anchors {a : Pt3} (ha : a ∈ normals) {u v w : ℝ} (h : x < y)
    (hx : valueAt a x u = 0) (hy : valueAt a y v = 0) (hz : valueAt a z w = 0) :
    w = lineHeight (through x y u v) z := by
  unfold valueAt at hx hy hz
  have hn : a.2.2 ≠ 0 := by
    intro he
    rw [he,zero_mul,add_zero] at hx hy
    have ha' : a.2.1 = 0 := (mul_eq_zero.mp (show a.2.1*(y-x)=0 by linarith)).resolve_right
      (sub_pos.mpr h).ne'
    have ha'' : a.1 = 0 := by simpa [ha'] using hx
    exact (normal_ne ha).elim (· ha'') fun h' => h'.elim (· ha') (· he)
  have hd := (sub_pos.mpr h).ne'
  simp only [lineHeight,through]
  field_simp
  apply mul_left_cancel₀ hn
  linear_combination (z-y)*hx + (x-z)*hy + (y-x)*hz

end
end BLBC.Sweep.Layers

