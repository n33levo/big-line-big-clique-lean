import BLBC.Section9.Slices

/-!
# Bounded marks converge to the unique physical line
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

lemma location_limit (hi : s.Nearby i) :
    Tendsto (fun n => origin (s.P n) (i n).1 (i n).2) along (𝓝 ω.1) := by
  obtain ⟨R,h⟩ := hi
  have ht : Tendsto (fun n => R / ((s.P n).card:ℝ)) along (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp s.grow).mono_left along_le)
  rw [tendsto_iff_dist_tendsto_zero]
  have hu := ht.add (tendsto_iff_dist_tendsto_zero.mp (s.center_lim.mono_left along_le))
  rw [zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => dist_nonneg
  filter_upwards [s.large,h] with n hn h'
  apply (dist_triangle _ (s.q n) _).trans
  apply add_le_add_left
  apply (le_div_iff₀' (by exact_mod_cast (by omega : 0 < (s.P n).card) : (0:ℝ) < (s.P n).card)).mpr
  simpa only [loc,site,zoom_norm] using h'.2

variable [IsProbabilityMeasure ξ] [NullSingletonClass ξ]

theorem parameter_limit (hi : s.Nearby i) :
    Tendsto (fun n => joinLine (i n).1 (i n).2) along (𝓝 (inverse ξ ω.1)) := by
  obtain ⟨x,y,hx,hy,_,_,ho⟩ := s.nearby_limits hi
  have hi' : ∀ᶠ n in along, i n ∈ pairs (s.P n) := hi.choose_spec.mono fun _ h => h.1
  obtain ⟨a,_,ha⟩ := compact_along isCompact_Icc (f := fun n => (i n).1.2)
    (hi'.mono fun n h => (s.unit n _ (mem_pairs.mp h).1).2)
  obtain ⟨b,_,hb⟩ := compact_along isCompact_Icc (f := fun n => (i n).2.2)
    (hi'.mono fun n h => (s.unit n _ (mem_pairs.mp h).2.1).2)
  let p := joinLine (x.1,a) (y.1,b)
  have hu : Tendsto (fun n => joinLine (i n).1 (i n).2) along (𝓝 p) := by
    have hm := (hb.sub ha).div (hy.fst_nhds.sub hx.fst_nhds) (sub_pos.mpr ho).ne'
    exact (ha.sub (hm.mul hx.fst_nhds)).prodMk_nhds hm
  have hv : Tendsto (fun n => vertex (s.P n) (joinLine (i n).1 (i n).2)) along (𝓝 ω.1) := by
    refine (s.location_limit hi).congr' (.of_forall fun n => ?_)
    rw [join_cut (s.inj n),cut_point (s.unit n)]
  let f := fun n => (joinLine (i n).1 (i n).2,vertex (s.P n) (joinLine (i n).1 (i n).2))
  have hnb : NeBot along := by infer_instance
  have h : NeBot (𝓝 (p,ω.1) ⊓ Filter.map f atTop) :=
    (hnb.map f).mono
      (le_inf (hu.prodMk_nhds hv) (Filter.map_mono along_le))
  obtain ⟨j,hj,hf⟩ := exists_seq_comp_tendsto h
  have hl := vertex_limit (A := s.P ∘ j) s.prod s.unit_ae (s.grow.comp hj)
    (s.spatial.comp hj) hf.fst_nhds
  have he : Φ ξ p = ω.1 := tendsto_nhds_unique hl hf.snd_nhds
  obtain ⟨u,hd,eu⟩ := s.inside
  have ep : p = inverse ξ ω.1 := (Second.unique s.unit_ae hd (he.trans eu.symm)).trans
    (by rw [← eu,inverse_left (det_pos s.unit_ae)])
  exact ep ▸ hu

end Scene

end
end BLBC.Sweep.Layers

