import BLBC.Section9.Across

/-!
# Lemma 9.2, the position bound for every cross pair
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
  {R : ℕ} {u v : Pt} {i j : ℕ → Pt} {x y : ℝ}

theorem lemma_9_2 (hn : near ξ x) (hxy : x < y)
    (hx : Tendsto (fun n => (i n).1) along (𝓝 x))
    (hy : Tendsto (fun n => (j n).1) along (𝓝 y))
    (hi : ∀ᶠ n in along, i n ∈ s.P n ∧ s.inStrip R u v n (i n))
    (hj : ∀ᶠ n in along, j n ∈ s.P n ∧ s.inStrip R u v n (j n)) :
    s.Nearby (fun n => (i n,j n)) := by
  have hij := hx.eventually_lt hy hxy
  obtain ⟨S,z,hz⟩ := s.across_cuts (p := fun n => (i n,j n)) (R := R) (u := u) (v := v)
    (hn.2 y hxy) hx hy ((hij.and (hi.and hj)).mono fun _ h => ⟨h.1,h.2.1.2,h.2.2.2⟩)
  let C := s.windowCount R u 0 + s.windowCount R v 0 +
    (s.windowCount S z 0 + s.windowCount S (-z) 0)
  refine ⟨(C:ℝ)+s.L,?_⟩
  filter_upwards [hi,hj,hij,hz,s.base_close R u,s.base_close R v,s.base_close S z,
    s.base_close S (-z),s.base_bound,s.large] with n h₁ h₂ h₃ h₄ ha hb hd he h₀ hcard
  have hp : (i n,j n) ∈ pairs (s.P n) :=
    mem_pairs.mpr ⟨h₁.1,h₂.1,by simp only [X_true (s.inj n)]; exact h₃⟩
  refine ⟨hp,?_⟩
  let l := (joinLine (i n) (j n)).swap
  have hc : (changes (s.P n) l (s.base n)).card ≤ C :=
    (Finset.card_le_card (bracket_cover _ _ h₃ h₁.2 h₂.2 h₄.1 h₄.2)).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add ha hb))
        ((Finset.card_union_le _ _).trans (Nat.add_le_add hd he))))
  have hdist : dist (s.prefixAt n l) (s.prefixAt n (s.base n)) ≤ C :=
    (foot_dist (by omega) (s.unit n) _ _ _).trans (Nat.cast_le.mpr hc)
  have hl : s.loc n (i n,j n) = s.prefixAt n l := by
    unfold prefixAt l
    rw [foot_join (s.inj n)]
    rfl
  rw [hl,← dist_zero_right]
  exact (dist_triangle _ (s.prefixAt n (s.base n)) _).trans
    (add_le_add hdist (by rwa [dist_zero_right]))

end Scene

end
end BLBC.Sweep.Layers

