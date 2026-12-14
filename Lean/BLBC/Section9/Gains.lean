import BLBC.Section9.Brackets

/-!
# Large gains and losses compared to a fixed pair of outer cuts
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

def base (s : Scene ξ ω φ) (n : ℕ) := carrier (s.P n) (s.q n)

lemma slice_zero (R n : ℕ) : s.slice R 0 n = s.base n := by
  simp [slice,base,cut,back,atOffset]

lemma base_close (R : ℕ) (u : Pt) :
    ∀ᶠ n in along, (changes (s.P n) (s.slice R u n) (s.base n)).card ≤ s.windowCount R u 0 := by
  simpa only [s.slice_zero] using s.bounded_changes R u 0

lemma base_bound : ∀ᶠ n in along, ‖s.prefixAt n (s.base n)‖ ≤ s.L := by
  simpa only [s.slice_zero,Nat.cast_zero,zero_mul,add_zero] using s.slice_bound 0 0

def cost (s : Scene ξ ω φ) (R : ℕ) (u : Pt) (n : ℕ) (i : Probe) :=
  trueSum (s.P n) (s.slice R u n) (probe i)

lemma cost_bound (R : ℕ) (u : Pt) (i : Probe) :
    ∀ᶠ n in along, |s.cost R u n i - s.cost R 0 n i| ≤ s.windowCount R u 0 := by
  filter_upwards [s.bounded_changes R u 0] with n hn
  exact (trueSum_bound (s.inj n) _ _ _).trans (Nat.cast_le.mpr hn)

def effect (ξ : Measure ℝ) (i : Probe) (u : Pt) := evalGrad (gradients ξ (.inl i)) u

lemma large_gain {i : Probe} {u v : Pt} (h : effect ξ i u < effect ξ i v) (M : ℝ) :
    ∀ᶠ k in atTop, ∀ᶠ n in along,
      s.cost (φ k).factorial u n i + M < s.cost (φ k).factorial v n i := by
  have hR : Tendsto (fun p : ℕ × ℕ => ((φ p.1).factorial:ℝ)) iter atTop :=
    (tendsto_natCast_atTop_atTop.comp (factorial_tendsto_atTop.comp s.mono.tendsto_atTop)).comp
      (tendsto_fst.mono_left curry_le_prod)
  have ht (z : Pt) : Tendsto (fun p => Local.positions s.P s.q φ (.inl i) p z) iter
      (𝓝 (effect ξ i z)) := (s.counts _ isCompact_singleton).tendsto_at (mem_singleton z)
  have hu := (ht u).add ((tendsto_const_nhds (x := M)).div_atTop hR)
  rw [add_zero] at hu
  apply Eventually.mono (eventually_curry_iff.mp (hu.eventually_lt (ht v) h))
  intro k hk
  filter_upwards [hk.filter_mono along_le] with n hn
  have hpos : (0:ℝ) < (φ k).factorial := by exact_mod_cast Nat.factorial_pos _
  simp only [Local.positions,gainAt,centered,← add_div] at hn
  have hh := (div_lt_div_iff_of_pos_right hpos).mp hn
  unfold cost slice
  change trueSum _ _ (test (.inl i)) + M < trueSum _ _ (test (.inl i))
  linarith only [hh]

lemma rise {i : Probe} {u : Pt} (h : 0 < effect ξ i u) (R : ℕ) (v : Pt) :
    ∀ᶠ k in atTop, ∀ᶠ n in along, s.cost R v n i < s.cost (φ k).factorial u n i := by
  have h' : effect ξ i 0 < effect ξ i u := by simpa [effect] using h
  filter_upwards [s.large_gain h' (s.windowCount R v 0)] with k hk
  filter_upwards [hk,s.cost_bound R v i] with n hn hcost
  have he : s.cost (φ k).factorial 0 n i = s.cost R 0 n i := by simp [cost,s.slice_zero]
  linarith only [he,hn,(abs_le.mp hcost).2]

lemma fall {i : Probe} {u : Pt} (h : effect ξ i u < 0) (R : ℕ) (v : Pt) :
    ∀ᶠ k in atTop, ∀ᶠ n in along, s.cost (φ k).factorial u n i < s.cost R v n i := by
  have h' : effect ξ i u < effect ξ i 0 := by simpa [effect] using h
  filter_upwards [s.large_gain h' (s.windowCount R v 0)] with k hk
  filter_upwards [hk,s.cost_bound R v i] with n hn hcost
  have he : s.cost (φ k).factorial 0 n i = s.cost R 0 n i := by simp [cost,s.slice_zero]
  linarith only [he,hn,(abs_le.mp hcost).1]

end Scene

end
end BLBC.Sweep.Layers

