import BLBC.Section9.Witnesses

/-!
# The two comparisons for a moving pair with distinct limiting abscissas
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

variable [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {R : ℕ} {u v : Pt} {p : ℕ → Index} {x y : ℝ}

def inStrip (s : Scene ξ ω φ) (R : ℕ) (u v : Pt) (n : ℕ) (i : Pt) :=
  withinCuts (s.slice R u n) (s.slice R v n) i

lemma across_cuts (hh : 0 < ξ (Ioo x y))
    (hx : Tendsto (fun n => (p n).1.1) along (𝓝 x))
    (hy : Tendsto (fun n => (p n).2.1) along (𝓝 y))
    (hij : ∀ᶠ n in along, (p n).1.1 < (p n).2.1 ∧ s.inStrip R u v n (p n).1 ∧
      s.inStrip R u v n (p n).2) :
    ∃ (S : ℕ) (z : Pt), ∀ᶠ n in along,
      Across (p n).1 (p n).2 (s.slice S z n) (joinLine (p n).1 (p n).2).swap ∧
      Across (p n).1 (p n).2 (joinLine (p n).1 (p n).2).swap (s.slice S (-z) n) := by
  obtain ⟨a,c,b,ha,hac,hcb,hb,z,i,j,hi,hj,h₁,h₂⟩ := s.opposite_tests hh
  have h₃ : effect ξ i (-z) < 0 := by rw [effect,map_neg]; exact neg_neg_of_pos h₁
  have h₄ : 0 < effect ξ j (-z) := by rw [effect,map_neg]; exact neg_pos.mpr h₂
  obtain ⟨k,hk₁,hk₂,hk₃,hk₄⟩ :=
    ((s.rise h₁ R v).and ((s.fall h₂ R u).and ((s.fall h₃ R u).and (s.rise h₄ R v)))).exists
  refine ⟨(φ k).factorial,z,?_⟩
  filter_upwards [hij,hx.eventually_lt_const ha,hy.eventually_const_lt hb,
    hk₁,hk₂,hk₃,hk₄] with n hn hleft hright e₁ e₂ e₃ e₄
  let d := (joinLine (p n).1 (p n).2).swap
  have hs₁ : ∀ r ∈ tsupport (⇑(probe i)), r ∈ Icc (p n).1.1 (p n).2.1 := by
    intro r hr
    exact ⟨(hleft.trans (hi hr).1).le,((hi hr).2.trans (hcb.trans hright)).le⟩
  have hs₂ : ∀ r ∈ tsupport (⇑(probe j)), r ∈ Icc (p n).1.1 (p n).2.1 := by
    intro r hr
    exact ⟨((hleft.trans hac).trans (hj hr).1).le,((hj hr).2.trans hright).le⟩
  have hmono (f : Probe) (hf : ∀ r ∈ tsupport (⇑(probe f)), r ∈ Icc (p n).1.1 (p n).2.1) :
      s.cost R u n f ≤ trueSum (s.P n) d (probe f) ∧
      trueSum (s.P n) d (probe f) ≤ s.cost R v n f :=
    ⟨trueSum_mono (s.inj n) fun r hr => (inside_join hn.1 hn.2.1 hn.2.2 (hf r hr)).1.le,
      trueSum_mono (s.inj n) fun r hr => (inside_join hn.1 hn.2.1 hn.2.2 (hf r hr)).2.le⟩
  obtain ⟨a₁,ha₁,h₅⟩ := height_witness (s.inj n) ((hmono i hs₁).2.trans_lt e₁)
  obtain ⟨b₁,hb₁,h₆⟩ := height_witness (s.inj n) (e₂.trans_le (hmono j hs₂).1)
  obtain ⟨a₂,ha₂,h₇⟩ := height_witness (s.inj n) (e₃.trans_le (hmono i hs₁).1)
  obtain ⟨b₂,hb₂,h₈⟩ := height_witness (s.inj n) ((hmono j hs₂).2.trans_lt e₄)
  exact ⟨⟨a₁,b₁,hleft.trans (hi ha₁).1,(hi ha₁).2.trans (hj hb₁).1,(hj hb₁).2.trans hright,h₅,h₆⟩,
    ⟨a₂,b₂,hleft.trans (hi ha₂).1,(hi ha₂).2.trans (hj hb₂).1,(hj hb₂).2.trans hright,h₇,h₈⟩⟩

end Scene

end
end BLBC.Sweep.Layers

