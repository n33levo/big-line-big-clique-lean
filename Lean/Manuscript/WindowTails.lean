import Manuscript.Gaps

/-! §10.2, uniform integrability of the total counts on bounded windows.
A finite initial segment is absorbed by the largest number of pairs. -/
namespace BLBC.Sweep.Local.Manuscript
open MeasureTheory Filter Topology Set Metric Finset Classical
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2500

variable {P : Finset Pt} {E Q : Set Pt} {R δ K : ℝ} {L : ℕ}

def windowTail (P : Finset Pt) (E : Set Pt) (K : ℝ) (q : Pt) : ℝ≥0∞ :=
  if K < ((hits P (pairs P) E q).card:ℝ) then count P (pairs P) E q else 0

lemma large_count (hn : 0 < P.card) (hx : InjOn Prod.fst (P : Set Pt))
    (hs : ∀ p ∈ P, p ∈ square) (hl : LineBound P L)
    (hb : E ⊆ closedBall 0 R) (hd : 0 < δ) (hk : 2 * (capacity L R / δ) ≤ K) (q : Pt) :
    windowTail P E K q ≤ 2 * count P (closePairs P δ) E q := by
  let S := hits P (pairs P) E q
  let T := S.filter fun i => δ < dist i.1.1 i.2.1
  let V := hits P (closePairs P δ) E q
  have hp : T ⊆ pairs P := (filter_subset _ _).trans (filter_subset _ _)
  have hu : ∀ i ∈ T, ‖site P q i‖ ≤ R := by
    intro i hi
    have h := hb (mem_filter.mp (mem_filter.mp hi).1).2
    rwa [mem_closedBall,dist_zero_right] at h
  have ht : (T.card:ℝ) ≤ capacity L R / δ := by
    rw [le_div_iff₀ hd,← nsmul_eq_mul,← Finset.sum_const]
    refine le_trans (sum_le_sum ?_) (packing hn hx hs hl hp hu)
    intro i hi
    have hg := (mem_filter.mp hi).2
    have hg' := (mem_pairs.mp (hp hi)).2.2
    rw [X_true hx, X_true hx] at hg'
    rw [dist_comm,Real.dist_eq,abs_of_pos (sub_pos.mpr hg')] at hg
    exact hg.le
  have hu' : S ⊆ T ∪ V := by
    intro i hi
    by_cases h : δ < dist i.1.1 i.2.1
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨(mem_filter.mp hi').1,le_of_not_gt h⟩,he⟩)
  have hc : (S.card:ℝ) ≤ T.card + (V.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hu').trans (card_union_le _ _)
  unfold windowTail
  split_ifs with h
  · change K < (S.card:ℝ) at h
    have h' : (S.card:ℝ) ≤ 2 * (V.card:ℝ) := by linarith
    change (S.card:ℝ≥0∞) ≤ 2 * (V.card:ℝ≥0∞)
    exact_mod_cast h'
  · exact zero_le

variable {A : ℕ → Finset Pt} {ξ : Measure ℝ} [NullSingletonClass ξ]
  {ν : ProbabilityMeasure Pt} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem uniform_window_tails (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (ht : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν))
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hl : ∀ n, LineBound (A n) L)
    (hb : E ⊆ closedBall 0 R) (hm : MeasurableSet E) (hv : 0 < volume Q)
    {q : ℕ → Ω → Pt} (hq : ∀ n, MeasurePreserving (q n) μ (centers Q))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, (∫⁻ z, windowTail (A n) E K (q n z) ∂μ) ≤ ε := by
  have hfin : volume E ≠ ∞ :=
    ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_lt_top.ne (measure_mono hb)
  obtain ⟨δ,hd,h⟩ := small_fraction he ht hn (C := (volume Q)⁻¹ * volume E * 2)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hv.ne') hfin)
      (by norm_num)) hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (hn.eventually (eventually_gt_atTop 0)))
  let J := (Finset.range N).sup fun n => (pairs (A n)).card
  let K : ℝ := max (2 * (capacity L R / δ)) (J:ℝ)
  refine ⟨K,le_trans (Nat.cast_nonneg _) (le_max_right _ _),fun n => ?_⟩
  by_cases hne : N ≤ n
  · obtain ⟨hf,hpos⟩ := hN n hne
    apply le_trans (lintegral_mono (fun z =>
      large_count hpos (hx n) (hs n) (hl n) hb hd (le_max_left _ _) (q n z)))
    rw [lintegral_const_mul' 2 _ (by norm_num),
      ← lintegral_map (count_meas _ _ hm) (hq n).measurable, (hq n).map_eq]
    apply le_trans (mul_le_mul_right (moment _ Q hpos hm) _)
    refine le_trans ?_ hf
    exact le_of_eq (by ac_rfl)
  · have hcard : (pairs (A n)).card ≤ J :=
      Finset.le_sup (f := fun n => (pairs (A n)).card) (mem_range.mpr (lt_of_not_ge hne))
    have hz (z : Ω) : windowTail (A n) E K (q n z) = 0 := by
      apply ite_eq_right
      apply not_lt.mpr
      refine le_trans ?_ (le_max_right _ _)
      have h' : (hits (A n) (pairs (A n)) E (q n z)).card ≤ J :=
        (Finset.card_le_card (filter_subset _ _)).trans hcard
      exact_mod_cast h'
    simp only [hz,lintegral_zero,zero_le]

end
end BLBC.Sweep.Local.Manuscript
