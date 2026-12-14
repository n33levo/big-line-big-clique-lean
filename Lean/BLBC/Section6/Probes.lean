import BLBC.Section5.Tests
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A countable family detecting positive signed mass in open intervals

A finite rational net of a compact set gives a Lipschitz function equal
to one on that set and zero outside a prescribed neighborhood.
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Metric BoundedContinuousFunction
open scoped NNReal
noncomputable section

abbrev Probe := Finset ℚ × ℕ

def centers (s : Finset ℚ) : Set ℝ := (fun a : ℚ => (a:ℝ)) '' (s : Set ℚ)
def probe (i : Probe) : ℝ →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x => clip (2 - (i.2+1:ℝ) * infDist x (centers i.1)))
    (clip.continuous.comp (continuous_const.sub (continuous_const.mul (continuous_infDist_pt _))))
    1 (fun _ => (abs_of_nonneg (clip_mem _).1).trans_le (clip_mem _).2)

lemma probe_mem (i : Probe) (x : ℝ) : probe i x ∈ Set.Icc (0:ℝ) 1 :=
  clip_mem (2 - (i.2+1:ℝ) * infDist x (centers i.1))

def probeK (i : Probe) : ℝ≥0 := i.2+1

lemma probe_lip (i : Probe) : LipschitzWith (probeK i) (probe i) := by
  have h : LipschitzWith (probeK i) (fun t : ℝ => 2 - (i.2+1:ℝ)*t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq,probeK,NNReal.coe_add,NNReal.coe_one,NNReal.coe_natCast]
    rw [show 2 - (i.2+1:ℝ)*x - (2 - (i.2+1:ℝ)*y) = -(i.2+1:ℝ)*(x-y) by ring,
      abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (i.2+1:ℝ))]
  have hc := clip_lip.comp (h.comp (lipschitz_infDist_pt (centers i.1)))
  rw [one_mul,mul_one] at hc
  exact hc

lemma rational_net {K : Set ℝ} (hk : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ s, K ⊆ thickening r (centers s) ∧ centers s ⊆ thickening r K := by
  let C : Set ℚ := {q | (q:ℝ) ∈ thickening r K}
  have h : K ⊆ ⋃ q ∈ C, ball (q:ℝ) r := by
    intro x hx
    obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_dist_lt x hr
    have hm : q ∈ C := mem_thickening_iff.mpr ⟨x,hx,(dist_comm _ _).trans_lt hq⟩
    exact Set.mem_biUnion hm (mem_ball.mpr hq)
  obtain ⟨S,hs,hf,hcover⟩ := hk.elim_finite_subcover_image (c := fun q : ℚ => ball (q:ℝ) r)
    (fun _ _ => isOpen_ball) h
  refine ⟨hf.toFinset,?_,?_⟩
  · intro x hx
    obtain ⟨q,hq,hm⟩ := Set.mem_iUnion₂.mp (hcover hx)
    exact mem_thickening_iff.mpr ⟨q,⟨q,hf.mem_toFinset.mpr hq,rfl⟩,hm⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact hs (hf.mem_toFinset.mp hq)

lemma probe_cover {K : Set ℝ} (hk : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    ∃ s, (∀ x ∈ K, probe (s,n) x = 1) ∧
      Function.support (⇑(probe (s,n))) ⊆ thickening (3 / (n+1:ℝ)) K := by
  have hn : 0 < (n+1:ℝ) := by positivity
  obtain ⟨s,hs,hmem⟩ := rational_net hk (by positivity : 0 < 1 / (n+1:ℝ))
  obtain ⟨y,hy⟩ := hne
  obtain ⟨a,ha,_⟩ := mem_thickening_iff.mp (hs hy)
  have hc : (centers s).Nonempty := ⟨a,ha⟩
  refine ⟨s,?_,?_⟩
  · intro x hx
    have h := (mem_thickening_iff_infDist_lt hc).mp (hs hx)
    have h' : 1 ≤ 2 - (n+1:ℝ)*infDist x (centers s) := by
      linarith [(lt_div_iff₀ hn).mp h]
    exact min_eq_right (h'.trans (le_max_left _ _))
  · intro x hx
    have h : infDist x (centers s) < 2 / (n+1:ℝ) := by
      rw [lt_div_iff₀ hn]
      by_contra! h'
      apply hx
      change min (max (2 - (n+1:ℝ)*infDist x (centers s)) 0) 1 = 0
      rw [max_eq_right (by linarith),min_eq_left zero_le_one]
    obtain ⟨z,hz,hxz⟩ := (infDist_lt_iff hc).mp h
    obtain ⟨t,ht,hzt⟩ := mem_thickening_iff.mp (hmem hz)
    apply mem_thickening_iff.mpr
    refine ⟨t,ht,(dist_triangle _ _ _).trans_lt ((add_lt_add hxz hzt).trans_eq ?_)⟩
    rw [← add_div]
    norm_num

lemma probe_approx {K : Set ℝ} (hk : IsCompact K) (hne : K.Nonempty) :
    ∃ i : ℕ → Probe, (∀ x, Tendsto (fun n => probe (i n) x) atTop (𝓝 (ind K x))) ∧
      (∀ U : Set ℝ, IsOpen U → K ⊆ U → ∀ᶠ n in atTop, Function.support (⇑(probe (i n))) ⊆ U) := by
  choose s hs ht using probe_cover hk hne
  have hu (U : Set ℝ) (hop : IsOpen U) (hku : K ⊆ U) :
      ∀ᶠ n in atTop, Function.support (⇑(probe (s n,n))) ⊆ U := by
    obtain ⟨δ,hd,hδ⟩ := hk.exists_thickening_subset_open hop hku
    have hlim : Tendsto (fun n : ℕ => 3 / (n+1:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop)
    filter_upwards [hlim.eventually_lt_const hd] with n hn
    exact (ht n).trans ((thickening_mono hn.le _).trans hδ)
  refine ⟨fun n => (s n,n),?_,hu⟩
  intro x
  apply tendsto_const_nhds.congr'
  by_cases hx : x ∈ K
  · filter_upwards with n
    rw [ind,Set.indicator_of_mem hx,hs n x hx]
  · filter_upwards [hu {x}ᶜ isClosed_singleton.isOpen_compl
      (Set.subset_compl_comm.mp (Set.singleton_subset_iff.mpr hx))] with n hn
    rw [ind,Set.indicator_of_notMem hx]
    exact (Function.notMem_support.mp (mt (@hn x) (by simp))).symm

end
end BLBC.Sweep
