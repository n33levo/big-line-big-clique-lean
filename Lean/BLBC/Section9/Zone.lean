import BLBC.Section9.AtMark

/-!
# A neighborhood of the displacement has the correct strict comparisons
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

def scoreAt (s : Scene ξ ω φ) (i : Probe) (k n : ℕ) :=
  Local.centered (s.P n) (s.q n) (.inl i) (φ k).factorial

def Comparisons (s : Scene ξ ω φ) (i : Probe) (u v : Pt) (E : Set Pt) (k n : ℕ) :=
  ∀ p : Index, s.tag k n p ∈ E →
    s.scoreAt i k n (s.slice (φ k).factorial u n) <
      s.scoreAt i k n (joinLine p.1 p.2).swap ∧
    s.scoreAt i k n (joinLine p.1 p.2).swap <
      s.scoreAt i k n (s.slice (φ k).factorial v n)

lemma at_slice (i : Probe) (z : Pt) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in atTop, ∀ᶠ n in along,
      |effect ξ i z - s.scoreAt i k n (s.slice (φ k).factorial z n)| < δ := by
  have ht := (s.counts (.inl i) isCompact_singleton).tendsto_at (mem_singleton z)
  have he := eventually_curry_iff.mp (Metric.tendsto_nhds.mp ht δ hd)
  filter_upwards [he] with k hk
  filter_upwards [hk.filter_mono along_le] with n hn
  rw [dist_comm,Real.dist_eq] at hn
  exact hn

lemma score_zone {i : Probe} {u v z : Pt}
    (h₁ : effect ξ i u < effect ξ i z) (h₂ : effect ξ i z < effect ξ i v) :
    ∃ E : Set Pt, IsOpen E ∧ z ∈ E ∧
      ∀ᶠ k in atTop, ∀ᶠ n in along, s.Comparisons i u v E k n := by
  let δ := min (effect ξ i z - effect ξ i u) (effect ξ i v - effect ξ i z) / 4
  have hd : 0 < δ := div_pos (lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂)) (by norm_num)
  have he₁ : 4*δ ≤ effect ξ i z - effect ξ i u := by
    unfold δ; linarith only [min_le_left (effect ξ i z - effect ξ i u) (effect ξ i v - effect ξ i z)]
  have he₂ : 4*δ ≤ effect ξ i v - effect ξ i z := by
    unfold δ; linarith only [min_le_right (effect ξ i z - effect ξ i u) (effect ξ i v - effect ξ i z)]
  let E := ball z 1 ∩ {x | |effect ξ i z - effect ξ i x| < δ}
  have hf : Continuous (effect ξ i) := (evalGrad _).continuous
  have ho : IsOpen E := isOpen_ball.inter (isOpen_lt (continuous_const.sub hf).abs continuous_const)
  refine ⟨E,ho,⟨mem_ball_self zero_lt_one,by simpa using hd⟩,?_⟩
  filter_upwards [s.at_slice i u hd,s.at_slice i v hd,s.marks_estimate i
    (isCompact_closedBall z 1) hd] with k ha hb hc
  filter_upwards [ha,hb,hc] with n hu hv hm p hp
  have hz : |effect ξ i z - effect ξ i (s.tag k n p)| < δ := hp.2
  have hh : |effect ξ i (s.tag k n p) - s.scoreAt i k n (joinLine p.1 p.2).swap| < δ := by
    rw [← Real.dist_eq]
    exact hm p (ball_subset_closedBall hp.1)
  rw [abs_lt] at hu hv hz hh
  constructor <;> linarith only [hu,hv,hz,hh,hd,he₁,he₂]

end Scene

end
end BLBC.Sweep.Layers

