import BLBC.Section9.Margins

/-!
# Positive gains give actual retained labels
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

variable {P : Finset Pt} {a b : Pt} {l r : ℝ} {i : Probe}

lemma retained_bound (hx : InjOn Prod.fst (P : Set Pt)) (ha : avoids P a) (b : Pt)
    (hi : tsupport (⇑(probe i)) ⊆ Icc l r) :
    trueSum P b (probe i) - trueSum P a (probe i) ≤ (strip P l r a b).card := by
  rw [trueSum_eq hx,trueSum_eq hx,← sum_sub_distrib,strip,← sum_boole]
  apply sum_le_sum
  intro k hk
  have he := ha k hk
  rw [X_true hx] at he
  have h := probe_mem i k.1
  rw [indicator_def,indicator_def]
  by_cases hz : probe i k.1 = 0
  · simp only [hz,mul_zero,sub_zero]
    split <;> simp
  have hv := hi (subset_tsupport _ hz)
  unfold withinCuts
  split_ifs <;> simp only [one_mul,zero_mul] <;> grind

lemma retained (hx : InjOn Prod.fst (P : Set Pt)) (ha : avoids P a) {V : Set ℝ}
    (hi : tsupport (⇑(probe i)) ⊆ V) (hV : V ⊆ Icc l r)
    (hg : trueSum P a (probe i) < trueSum P b (probe i)) :
    ∃ p ∈ strip P l r a b, p.1 ∈ V := by
  by_contra! hn
  apply hg.not_ge
  rw [trueSum_eq hx,trueSum_eq hx]
  apply sum_le_sum
  intro k hk
  by_cases hz : probe i k.1 = 0
  · simp [hz]
  have hv := hi (subset_tsupport _ hz)
  have hn' : ¬ withinCuts a b k := fun h => hn k (strip_mem.mpr ⟨hk,hV hv,h⟩) hv
  have he := ha k hk
  rw [X_true hx] at he
  have hl := (probe_mem i k.1).1
  rw [indicator_def,indicator_def]
  unfold withinCuts at hn'
  split_ifs <;> simp only [one_mul,zero_mul] <;> grind

namespace Scene

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {ω : Process} {φ : ℕ → ℕ} (s : Scene ξ ω φ)

def slab (s : Scene ξ ω φ) (l r : ℝ) (k n : ℕ) :=
  s.layerSet l r (φ k).factorial (verticalMove ξ (-1)) (verticalMove ξ 1) n

lemma enough (h : rich ξ l r) (M : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ n in along, M < (s.slab l r k n).card := by
  obtain ⟨i,hi,hm⟩ := positive_probe isOpen_Ioo h.2.1
  filter_upwards [s.strip_growth hm M] with k hk
  filter_upwards [hk] with n hn
  have h₁ : (M:ℝ) < (s.slab l r k n).card := by
    apply lt_of_lt_of_le _ (retained_bound (s.inj n) (carrier_avoids _ _) _ (hi.trans Ioo_subset_Icc_self))
    exact (lt_sub_iff_add_lt'.mpr hn)
  exact_mod_cast h₁

lemma separated (h : rich ξ l r) :
    ∃ a b, a < b ∧ ∀ᶠ k in atTop, ∀ᶠ n in along,
      (∃ p ∈ s.slab l r k n, p.1 < a) ∧ (∃ p ∈ s.slab l r k n, b < p.1) := by
  obtain ⟨a,b,hab,i,j,hi,hj,h₁,h₂⟩ := inside_tests h
  refine ⟨a,b,hab,?_⟩
  have hla : l < a := by
    by_contra! h'
    have hz (x : ℝ) : probe i x = 0 := by
      by_contra hne
      exact h'.not_gt (lt_trans (hi (subset_tsupport _ hne)).1 (hi (subset_tsupport _ hne)).2)
    simp [strength,hz] at h₁
  have hbr : b < r := by
    by_contra! h'
    have hz (x : ℝ) : probe j x = 0 := by
      by_contra hne
      exact h'.not_gt (lt_trans (hj (subset_tsupport _ hne)).1 (hj (subset_tsupport _ hne)).2)
    simp [strength,hz] at h₂
  filter_upwards [s.strip_growth h₁ 0,s.strip_growth h₂ 0] with k hk₁ hk₂
  filter_upwards [hk₁,hk₂] with n hn₁ hn₂
  rw [add_zero] at hn₁ hn₂
  obtain ⟨p,hp,hp'⟩ := retained (l := l) (r := r) (s.inj n) (carrier_avoids _ _) hi
    (fun _ h => ⟨h.1.le,(h.2.trans (hab.trans hbr)).le⟩) hn₁
  obtain ⟨q,hq,hq'⟩ := retained (l := l) (r := r) (s.inj n) (carrier_avoids _ _) hj
    (fun _ h => ⟨((hla.trans hab).trans h.1).le,h.2.le⟩) hn₂
  exact ⟨⟨p,hp,hp'.2⟩,q,hq,hq'.1⟩

end Scene

end
end BLBC.Sweep.Layers

