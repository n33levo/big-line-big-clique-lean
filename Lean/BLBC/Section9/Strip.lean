import BLBC.Section9.Blockers

/-!
# The two-layer restriction is convex and uniformly finite
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

def strip (P : Finset Pt) (l r : ℝ) (a b : Pt) : Finset Pt :=
  P.filter (fun i => i.1 ∈ Icc l r ∧ withinCuts a b i)

variable {P : Finset Pt} {l r : ℝ} {a b i : Pt}

lemma strip_mem : i ∈ strip P l r a b ↔ i ∈ P ∧ i.1 ∈ Icc l r ∧ withinCuts a b i :=
  mem_filter

lemma mix_height (a i j : Pt) {x y : ℝ} (he : x + y = 1) :
    lineHeight a (x • i + y • j).1 = x * lineHeight a i.1 + y * lineHeight a j.1 := by
  simp only [lineHeight,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  linear_combination -a.2 * he

lemma strip_restriction (P : Finset Pt) (l r : ℝ) (a b : Pt) :
    ConvexRestriction P (strip P l r a b) := by
  refine ⟨filter_subset _ _,{i : Pt | i.1 ∈ Icc l r ∧ withinCuts a b i},?_,fun i hi =>
    by simp only [strip_mem,hi,true_and,Set.mem_ofPred_eq]⟩
  intro i hi j hj x y hx hy he
  change i.1 ∈ Icc l r ∧ withinCuts a b i at hi
  change j.1 ∈ Icc l r ∧ withinCuts a b j at hj
  refine ⟨(convex_Icc l r) hi.1 hj.1 hx hy he,?_⟩
  rw [withinCuts,mix_height a i j he,mix_height b i j he,Prod.snd_add,Prod.smul_snd,
    Prod.smul_snd,smul_eq_mul,smul_eq_mul]
  have hsum {s t u v : ℝ} (h₁ : s < t) (h₂ : u < v) : x*s+y*u < x*t+y*v := by
    rcases hx.eq_or_lt with h|h
    · have h' : 0 < y := by linarith
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁.le hx) (mul_lt_mul_of_pos_left h₂ h')
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ h) (mul_le_mul_of_nonneg_left h₂.le hy)
  exact ⟨hsum hi.2.1 hj.2.1,hsum hi.2.2 hj.2.2⟩

lemma strip_subset (P : Finset Pt) (l r : ℝ) (a b : Pt) :
    strip P l r a b ⊆ changes P a b := by
  intro k hk
  obtain ⟨hk,_,h₁,h₂⟩ := strip_mem.mp hk
  exact mem_filter.mpr ⟨hk,by
    rw [indicator_def,indicator_def,ite_eq_right h₁.not_gt,ite_eq_left h₂]
    exact zero_ne_one⟩

namespace Scene
variable {ξ : Measure ℝ} {ω : Process} {φ : ℕ → ℕ} (s : Scene ξ ω φ)

def layerSet (s : Scene ξ ω φ) (l r : ℝ) (R : ℕ) (u v : Pt) (n : ℕ) :=
  strip (s.P n) l r (s.slice R u n) (s.slice R v n)

lemma layer_size (l r : ℝ) (R : ℕ) (u v : Pt) :
    ∀ᶠ n in along, (s.layerSet l r R u v n).card ≤ s.windowCount R u v := by
  filter_upwards [s.bounded_changes R u v] with n hn
  exact (Finset.card_le_card (strip_subset _ _ _ _ _)).trans hn

lemma layer_limit {R : ℕ} {u v : Pt} {k : ℕ → Pt}
    (hk : ∀ᶠ n in along, k n ∈ s.layerSet l r R u v n) :
    ∃ x : EndMark, Tendsto (fun n => s.endpoint n (k n)) along (𝓝 x) ∧ near ξ x.1 :=
  s.change_limit (R := R) (u := u) (v := v) (hk.mono fun _ h => strip_subset _ _ _ _ _ h)

end Scene

end
end BLBC.Sweep.Layers

