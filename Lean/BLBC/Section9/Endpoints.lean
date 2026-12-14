import BLBC.Section9.Bounded

/-!
# Two-sided support, finite velocity and a positive limiting gap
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

variable {i : ℕ → Index}

lemma endpoint_limit (hi : ∀ᶠ n in along, i n ∈ pairs (s.P n))
    {z : Marked} (hz : Tendsto (fun n => s.mark n (i n)) along (𝓝 z))
    (hf : ordinary z.2.1) (hg : ordinary z.2.2.1) :
    Tendsto (fun n => s.endpoint n (i n).1) along (𝓝 (unpack z.2.1)) ∧
    Tendsto (fun n => s.endpoint n (i n).2) along (𝓝 (unpack z.2.2.1)) := by
  constructor
  · refine ((unpack_cont hf).tendsto.comp hz.snd_nhds.fst_nhds).congr' ?_
    filter_upwards [hi] with n hn
    exact unpack_pack (s.unit n _ (mem_pairs.mp hn).1) _
  · refine ((unpack_cont hg).tendsto.comp hz.snd_nhds.snd_nhds.fst_nhds).congr' ?_
    filter_upwards [hi] with n hn
    exact unpack_pack (s.unit n _ (mem_pairs.mp hn).2.1) _

theorem nearby_limits (hi : s.Nearby i) :
    ∃ x y : EndMark, Tendsto (fun n => s.endpoint n (i n).1) along (𝓝 x) ∧
      Tendsto (fun n => s.endpoint n (i n).2) along (𝓝 y) ∧
      near ξ x.1 ∧ near ξ y.1 ∧ x.1 < y.1 := by
  obtain ⟨h,k,hk,ht⟩ := s.slot_limit hi
  obtain ⟨hb,hc,hx,hy,ho⟩ := proper_endpoints s.proper hk
  obtain ⟨_,h⟩ := hi
  obtain ⟨he,hf⟩ := s.endpoint_limit (h.mono fun _ a => a.1) ht hb hc
  exact ⟨_,_,he,hf,hx,hy,ho⟩

lemma strict_gap (hi : s.Nearby i) {x y : ℝ}
    (hx : Tendsto (fun n => (i n).1.1) along (𝓝 x))
    (hy : Tendsto (fun n => (i n).2.1) along (𝓝 y)) : x < y := by
  obtain ⟨_,_,h₁,h₂,_,_,ho⟩ := s.nearby_limits hi
  rwa [tendsto_nhds_unique hx h₁.fst_nhds,tendsto_nhds_unique hy h₂.fst_nhds]

end Scene

end
end BLBC.Sweep.Layers

