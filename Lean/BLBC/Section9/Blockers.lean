import BLBC.Section9.Lemma92

/-!
# All original blockers retain strict intermediate abscissas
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

variable {i j k : ℕ → Pt}

lemma subpairs (hi : s.Nearby (fun n => (i n,j n)))
    (hk : ∀ᶠ n in along, k n ∈ s.P n ∧ k n ∈ openSegment ℝ (i n) (j n)) :
    s.Nearby (fun n => (i n,k n)) ∧ s.Nearby (fun n => (k n,j n)) := by
  obtain ⟨R,hR⟩ := hi
  have hh : ∀ᶠ n in along, ((i n,k n) ∈ pairs (s.P n) ∧ ‖s.loc n (i n,k n)‖ ≤ R) ∧
      ((k n,j n) ∈ pairs (s.P n) ∧ ‖s.loc n (k n,j n)‖ ≤ R) := by
    filter_upwards [hR,hk] with n h h'
    obtain ⟨ha,hb,hab⟩ := mem_pairs.mp h.1
    obtain ⟨h₁,h₂,_⟩ := blocker hab h'.2
    obtain ⟨e₁,e₂⟩ := origin_blocker hab h'.2
    refine ⟨⟨mem_pairs.mpr ⟨ha,h'.1,h₁⟩,?_⟩,mem_pairs.mpr ⟨h'.1,hb,h₂⟩,?_⟩
    · simp only [loc,site,e₁]; exact h.2
    · simp only [loc,site,e₂]; exact h.2
  exact ⟨⟨R,hh.mono fun _ h => h.1⟩,R,hh.mono fun _ h => h.2⟩

theorem strict_blocker (hi : s.Nearby (fun n => (i n,j n)))
    (hk : ∀ᶠ n in along, k n ∈ s.P n ∧ k n ∈ openSegment ℝ (i n) (j n))
    {x y z : ℝ} (hx : Tendsto (fun n => (i n).1) along (𝓝 x))
    (hy : Tendsto (fun n => (j n).1) along (𝓝 y))
    (hz : Tendsto (fun n => (k n).1) along (𝓝 z)) : x < z ∧ z < y := by
  obtain ⟨h₁,h₂⟩ := s.subpairs hi hk
  exact ⟨s.strict_gap h₁ hx hz,s.strict_gap h₂ hz hy⟩

def slopeAt (ξ : Measure ℝ) (ω : Process) := (inverse ξ ω.1).2

theorem velocity_lerp [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hi : s.Nearby (fun n => (i n,j n))) {θ : ℕ → ℝ} {r : ℝ}
    (hθ : ∀ᶠ n in along, k n ∈ s.P n ∧ 0 < θ n ∧ θ n < 1 ∧
      k n = (1-θ n) • i n + θ n • j n) (ht : Tendsto θ along (𝓝 r))
    {u v w : Pt} (hu : Tendsto (fun n => s.v n (i n)) along (𝓝 u))
    (hv : Tendsto (fun n => s.v n (j n)) along (𝓝 v))
    (hw : Tendsto (fun n => s.v n (k n)) along (𝓝 w)) :
    transverse (slopeAt ξ ω) w =
      (1-r)*transverse (slopeAt ξ ω) u + r*transverse (slopeAt ξ ω) v := by
  let c := fun n => ((j n).2-(i n).2)/((j n).1-(i n).1)
  have hc : Tendsto c along (𝓝 (slopeAt ξ ω)) := (s.parameter_limit hi).snd_nhds
  have hlim {a : ℕ → Pt} {b : Pt} (h : Tendsto a along (𝓝 b)) :
      Tendsto (fun n => transverse (c n) (a n)) along (𝓝 (transverse (slopeAt ξ ω) b)) :=
    h.snd_nhds.sub (hc.mul h.fst_nhds)
  apply tendsto_nhds_unique_of_eventuallyEq (hlim hw)
    (((tendsto_const_nhds.sub ht).mul (hlim hu)).add (ht.mul (hlim hv)))
  filter_upwards [hi.choose_spec,hθ] with n h he
  obtain ⟨hai,haj,hij⟩ := mem_pairs.mp h.1
  have hx := increasing (s.inj n) _ hai _ haj hij
  exact transverse_interpolation (s.motion n) hai haj he.1 he.2.1 he.2.2.1 he.2.2.2 hx.ne

end Scene

end
end BLBC.Sweep.Layers

