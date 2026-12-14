import BLBC.Section9.Zone

/-!
# Ordering every carrier on the retained abscissa interval
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

namespace Scene
variable {ξ : Measure ℝ} {ω : Process} {φ : ℕ → ℕ} (s : Scene ξ ω φ)

variable [IsProbabilityMeasure ξ] [NullSingletonClass ξ] {l r : ℝ}

def Placed (s : Scene ξ ω φ) (l r a b : ℝ) (E : Set Pt) (k n : ℕ) :=
  ∀ p : Index, s.tag k n p ∈ E → ∀ x ∈ Icc l r,
    lineHeight (s.slice (φ k).factorial (verticalMove ξ a) n) x <
      lineHeight (joinLine p.1 p.2).swap x ∧
    lineHeight (joinLine p.1 p.2).swap x <
      lineHeight (s.slice (φ k).factorial (verticalMove ξ b) n) x

lemma place_zone (h : rich ξ l r) {a b c : ℝ} (ha : a < c) (hb : c < b) :
    ∃ E : Set Pt, IsOpen E ∧ verticalMove ξ c ∈ E ∧
      ∀ᶠ k in atTop, ∀ᶠ n in along, s.Placed l r a b E k n := by
  obtain ⟨i,j,hi,hj,h₁,h₂⟩ := margins h
  have he (f : Probe) (hf : 0 < strength ξ f) :
      effect ξ f (verticalMove ξ a) < effect ξ f (verticalMove ξ c) ∧
      effect ξ f (verticalMove ξ c) < effect ξ f (verticalMove ξ b) := by
    simp only [s.vertical_effect]
    exact ⟨mul_lt_mul_of_pos_left ha hf,mul_lt_mul_of_pos_left hb hf⟩
  obtain ⟨E,hE,hE',he'⟩ := s.score_zone (he i h₁).1 (he i h₁).2
  obtain ⟨F,hF,hF',hf'⟩ := s.score_zone (he j h₂).1 (he j h₂).2
  refine ⟨E ∩ F,hE.inter hF,⟨hE',hF'⟩,?_⟩
  filter_upwards [he',hf'] with k hk₁ hk₂
  filter_upwards [hk₁,hk₂] with n hn₁ hn₂ p hp x hx
  have hR := Nat.factorial_pos (φ k)
  have hw {u v : Pt} (h₃ : s.scoreAt i k n u < s.scoreAt i k n v)
      (h₄ : s.scoreAt j k n u < s.scoreAt j k n v) : lineHeight u x < lineHeight v x := by
    obtain ⟨y,_,hy,ey⟩ := strict_gain (s.inj n) hR h₃
    obtain ⟨z,_,hz,ez⟩ := strict_gain (s.inj n) hR h₄
    exact between_heights (lt_of_lt_of_le (hi hy) hx.1) (lt_of_le_of_lt hx.2 (hj hz)) ey ez
  exact ⟨hw (hn₁ p hp.1).1 (hn₂ p hp.2).1,hw (hn₁ p hp.1).2 (hn₂ p hp.2).2⟩

omit [IsProbabilityMeasure ξ] [NullSingletonClass ξ] in
lemma middle_slice (R n : ℕ) : s.slice R (verticalMove ξ 0) n = s.base n := by
  have he : verticalMove ξ 0 = 0 := by ext <;> simp [verticalMove,linear]
  rw [he,s.slice_zero]

theorem regions (h : rich ξ l r) (d : Bool) :
    ∃ E : Set Pt, IsOpen E ∧ E.Nonempty ∧ ∀ᶠ k in atTop, ∀ᶠ n in along,
      ∀ p ∈ pairs (s.P n), s.tag k n p ∈ E →
      ∀ i, (i = p.1 ∨ i = p.2) → i.1 ∈ Icc l r →
        i ∈ s.slab l r k n ∧ 0 < orient d (offsetY (s.base n) i) := by
  let c : ℝ := if d then 1/2 else -1/2
  let a : ℝ := if d then 0 else -1
  let b : ℝ := if d then 1 else 0
  obtain ⟨E,hE,hE',he⟩ := s.place_zone h (a := -1) (b := 1) (c := c)
    (by unfold c; split <;> norm_num) (by unfold c; split <;> norm_num)
  obtain ⟨F,hF,hF',hf⟩ := s.place_zone h (a := a) (b := b) (c := c)
    (by unfold a c; split <;> norm_num) (by unfold b c; split <;> norm_num)
  refine ⟨E ∩ F,hE.inter hF,⟨_,hE',hF'⟩,?_⟩
  filter_upwards [he,hf] with k hk hk'
  filter_upwards [hk,hk'] with n hn hn' p hp hp' i hi hx
  obtain ⟨hi₁,hi₂,hi₃⟩ := mem_pairs.mp hp
  have hj := at_join (increasing (s.inj n) _ hi₁ _ hi₂ hi₃)
  have h₁ := hn p hp'.1 _ hx
  have h₂ := hn' p hp'.2 _ hx
  have heq : lineHeight (joinLine p.1 p.2).swap i.1 = i.2 := by
    rcases hi with rfl|rfl
    · exact hj.1
    · exact hj.2
  rw [heq] at h₁ h₂
  refine ⟨strip_mem.mpr ⟨?_,hx,h₁⟩,?_⟩
  · rcases hi with rfl|rfl
    · exact hi₁
    · exact hi₂
  · cases d <;> simp only [orient,a,b,Bool.false_eq_true,ite_true,ite_false,s.middle_slice,
      offsetY,neg_pos,sub_pos,sub_neg] at h₂ ⊢
    · exact h₂.2
    · exact h₂.1

end Scene

end
end BLBC.Sweep.Layers

