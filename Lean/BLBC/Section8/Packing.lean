import BLBC.Section8.Limit

/-!
# Deterministic packing bound for separated endpoints

A tile of gap y-x occupies area (y-x)/n². The tiles of pairs
with bounded spatial marks lie inside a common enlarged window.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Second

def capacity (L : ℕ) (R : ℝ) := volume.real (closedBall (0:Pt) (R+L))
def spread (i : Index) := i.2.1-i.1.1

variable {P : Finset Pt} {S : Finset Index} {q : Pt} {R : ℝ} {L : ℕ}

lemma zoom_norm (n : ℕ) (p q : Pt) : ‖zoom n p q‖ = n * dist p q := by
  rw [zoom,norm_smul,Real.norm_natCast,dist_eq_norm]

lemma within (hn : 0 < P.card) (hs : ∀ p ∈ P, p ∈ square) (hl : LineBound P L)
    {i : Index} (hi : ‖site P q i‖ ≤ R) {x : Pt} (h : x ∈ Second.cell P i.1 i.2) :
    zoom P.card q x ∈ closedBall (0:Pt) (R+L) := by
  rw [mem_closedBall,dist_zero_right,zoom_norm]
  rw [site,zoom_norm,dist_comm] at hi
  have hc : 0 < (P.card:ℝ) := by positivity
  have he := (le_div_iff₀' hc).mp (cell_distance hs hl h)
  rw [dist_comm] at he
  exact (mul_le_mul_of_nonneg_left (dist_triangle q (origin P i.1 i.2) x) hc.le).trans
    (by rw [mul_add]; exact add_le_add hi he)

lemma area_sum (hx : InjOn Prod.fst (P : Set Pt)) (hp : S ⊆ pairs P) :
    volume.real (⋃ i ∈ S, Second.cell P i.1 i.2) = (∑ i ∈ S, spread i) / (P.card:ℝ)^2 := by
  have hd : (S : Set Index).Pairwise (Function.onFun (AEDisjoint volume)
      (fun i => Second.cell P i.1 i.2)) := by
    intro i hi j _ hne
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [Second.exclusive_ae hx (hp hi)] with x h hmem
    exact hne (h hmem.1 j hmem.2)
  rw [measureReal_biUnion_finset₀ hd (fun i hi =>
    (cell_compact (hp hi)).measurableSet.nullMeasurableSet)
    (fun i hi => (cell_compact (hp hi)).measure_lt_top.ne),Finset.sum_div]
  exact sum_congr rfl fun i hi => cell_area hx (hp hi)

theorem packing (hn : 0 < P.card) (hx : InjOn Prod.fst (P : Set Pt))
    (hs : ∀ p ∈ P, p ∈ square) (hl : LineBound P L)
    (hp : S ⊆ pairs P) (hu : ∀ i ∈ S, ‖site P q i‖ ≤ R) :
    (∑ i ∈ S, spread i) ≤ capacity L R := by
  have hsub : (⋃ i ∈ S, Second.cell P i.1 i.2) ⊆ zoom P.card q ⁻¹' closedBall (0:Pt) (R+L) := by
    intro x hx'
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp hx'
    exact within hn hs hl (hu i hi) h
  have hf : volume (zoom P.card q ⁻¹' closedBall (0:Pt) (R+L)) ≠ ∞ := by
    rw [zoom_volume hn]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity))
      (isCompact_closedBall _ _).measure_lt_top.ne
  have h := measureReal_mono hsub hf
  rw [area_sum hx hp,Measure.real_def,zoom_volume hn,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_natCast,← div_eq_inv_mul] at h
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < (P.card:ℝ)^2)).mp h

lemma unit_norm {z : Pt} (hz : z ∈ unitCell) : ‖z‖ ≤ 1 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hz.1.1,
    abs_of_nonneg hz.2.1]
  exact max_le hz.1.2.le hz.2.2.le

lemma unit_packing (hn : 0 < P.card) (hx : InjOn Prod.fst (P : Set Pt))
    (hs : ∀ p ∈ P, p ∈ square) (hl : LineBound P L) (q : Pt) :
    (∑ i ∈ cluster P 0 q, spread i) ≤ capacity L 1 := by
  apply packing hn hx hs hl (q := q) (filter_subset _ _)
  intro i hi
  have h := (cluster_mem.mp hi).2
  rw [vector_zero,sub_zero] at h
  exact unit_norm h

end
end BLBC.Sweep.Local
