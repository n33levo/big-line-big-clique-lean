import BLBC.Section7.Moments
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniform interior containment of the second sweep
-/
namespace BLBC.Sweep.Second
open MeasureTheory Filter Topology Set Metric
noncomputable section

def undo (m q : Pt) : Pt :=
  ((q.1*m.2-q.2*m.1)/(m.2-m.1^2),(q.2-q.1*m.1)/(m.2-m.1^2))

def valid := {z : Pt × Pt | 0 < z.1.2-z.1.1^2 ∧ undo z.1 z.2 ∈ domain}

lemma valid_open : IsOpen valid := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hd,hz⟩
  have h : ContinuousAt (fun y : Pt × Pt => undo y.1 y.2) z := by
    unfold undo
    fun_prop (disch := exact hd.ne')
  exact inter_mem ((isOpen_lt (continuous_const (y := (0:ℝ))) (show Continuous
    (fun y : Pt × Pt => y.1.2-y.1.1^2) by fun_prop)).mem_nhds hd)
      (h (domain_open.mem_nhds hz))

variable {A : ℕ → Finset Pt} {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {ν : ProbabilityMeasure Pt} {Q : Set Pt}

theorem contains (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (ha : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν))
    (hs : ∀ n, ∀ i ∈ A n, i ∈ square) (hc : IsCompact Q) (hq : Q ⊆ linear ξ '' domain) :
    ∀ᶠ n in atTop, Q ⊆ polygon (A n) := by
  have hd := det_pos hξ
  have hsub : ({moments ξ} : Set Pt) ×ˢ Q ⊆ valid := by
    rintro ⟨m,q⟩ ⟨hm,h⟩
    change m = moments ξ at hm
    subst m
    exact ⟨hd,(linear_preimage hd q).mp (hq h)⟩
  obtain ⟨U,V,hu,_,hm,hv,h⟩ := generalized_tube_lemma isCompact_singleton hc valid_open hsub
  have ht := moments_limit hξ he hn ha hs
  filter_upwards [ht.eventually (hu.eventually_mem (singleton_subset_iff.mp hm)),
    hn.eventually (eventually_gt_atTop 0)] with n hne hpos q hq'
  have hv' := h (show (moments (marginal (A n)),q) ∈ U ×ˢ V from ⟨hne,hv hq'⟩)
  have hd' : 0 < detA (marginal (A n)) := hv'.1
  have hp : inverse (marginal (A n)) q ∈ domain := hv'.2
  exact (inverse_right hd' q) ▸ linear_in_polygon hpos (hs n) hp

theorem enlarged_contains (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (he : (ν : Measure Pt) = ξ.prod unitVolume) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (ha : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν))
    (hs : ∀ n, ∀ i ∈ A n, i ∈ square) (hc : IsCompact Q) (hq : Q ⊆ linear ξ '' domain) :
    ∃ δ > 0, cthickening δ Q ⊆ linear ξ '' domain ∧
      ∀ᶠ n in atTop, cthickening δ Q ⊆ polygon (A n) := by
  obtain ⟨δ,hδ,h⟩ := hc.exists_cthickening_subset_open (region_open (det_pos hξ)) hq
  exact ⟨δ,hδ,h,contains hξ he hn ha hs hc.cthickening h⟩

end
end BLBC.Sweep.Second
