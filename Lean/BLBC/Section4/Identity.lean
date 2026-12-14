import BLBC.Section4.Boundary

/-!
# The area identity for weak limits of the first sweep

The strict half-plane mark may differ from a tile point only on labels
in the tied block. This controls all bounded weighted prefixes at once.
-/
namespace BLBC.Sweep
open Classical Finset MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal
noncomputable section

variable {P : Finset Pt} {i j k : Pt} {L : ℕ} {c : Pt → ℝ} {p : Pt × Pt}

def weighted (P : Finset Pt) (c : Pt → ℝ) (f : Pt → ℝ) :=
  (∑ k ∈ P, c k * f k) / P.card

lemma OnTile.off_block (hc : OnTile P i j c) (hk : k ∈ P) (hn : k ∉ block P i j) :
    c k = if k ∈ below P i j then 1 else 0 := by
  have he : intercept P (slope P i j) k ≠ intercept P (slope P i j) i :=
    fun e => hn (mem_filter.mpr ⟨hk,e⟩)
  rcases lt_or_gt_of_ne he with h|h
  · rw [ite_eq_left (show k ∈ below P i j from mem_filter.mpr ⟨hk,h⟩)]
    exact (hc.2.2 k hk).1 (Prod.Lex.toLex_lt_toLex.mpr (.inl h))
  · rw [ite_eq_right (show k ∉ below P i j from fun e => h.not_gt (mem_filter.mp e).2)]
    exact (hc.2.2 k hk).2 (Prod.Lex.toLex_lt_toLex.mpr (.inl h))

lemma OnTile.weight_bound (hc : OnTile P i j c) (hL : LineBound P L)
    {f : Pt → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ k ∈ P, |f k| ≤ C) :
    |weighted P c f - weighted P (fun k => if k ∈ below P i j then 1 else 0) f| ≤
      L * C / P.card := by
  let b := fun k => if k ∈ below P i j then (1:ℝ) else 0
  let g := fun k => c k * f k - b k * f k
  have h : (∑ k ∈ block P i j, g k) = ∑ k ∈ P, g k := by
    apply sum_subset (filter_subset _ _)
    intro k hk hn
    exact sub_eq_zero.mpr (congrArg (· * f k) (hc.off_block hk hn))
  unfold weighted
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card),
    ← sum_sub_distrib,← h]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ k ∈ block P i j, |g k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ block P i j, C := by
      apply sum_le_sum
      intro k hk
      have hk' := (mem_filter.mp hk).1
      have hb : |c k - b k| ≤ 1 := by
        obtain ⟨h₁,h₂⟩ := hc.2.1 k hk'
        unfold b
        rw [abs_le]
        split <;> constructor <;> linarith
      unfold g
      rw [← sub_mul,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (hf _ hk')
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_block hL i j)) hC

theorem mark_dist (hL : LineBound P L) {x : Pt} (hx : x ∈ tile P i j) :
    dist x (base P i j) ≤ L / (P.card:ℝ) := by
  obtain ⟨c,hc,rfl⟩ := hx
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  constructor
  · simpa only [weighted,base,massPoint,mul_one] using
      hc.weight_bound hL (C := 1) (f := fun _ => 1) zero_le_one (by simp)
  · simpa only [weighted,base,massPoint,mul_one] using
      hc.weight_bound hL (C := 1) (f := R P) zero_le_one (fun k hk => by
        rw [abs_of_pos (R_pos hk)]; exact R_le hk)

/-- Clipping is only used to obtain a bounded continuous test on the ambient space. -/
def gap (x : PairMark) : ℝ := min 1 (max 0 (x.2.2 - x.2.1))

lemma gap_bounds (x : PairMark) : 0 ≤ gap x ∧ gap x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma gap_eq (hp : p ∈ pairs P) :
    gap (pairMark P p) = R P p.2 - R P p.1 := by
  obtain ⟨hi,hj,hx⟩ := mem_pairs.mp hp
  exact (min_eq_right (show max 0 (R P p.2-R P p.1) ≤ 1 from
    max_le zero_le_one ((sub_le_self _ (R_pos hi).le).trans (R_le hj)))).trans
      (max_eq_right (sub_nonneg.mpr (R_strict hi hx).le))

def areaTest (f : Pt →ᵇ ℝ) : PairMark →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x => gap x * f x.1)
    (by unfold gap; fun_prop) ‖f‖ (fun x => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (gap_bounds _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (gap_bounds _).2).trans
        (norm_coe_le_norm _ _))

lemma mass_areas (hn : 2 ≤ P.card) :
    (∑ p ∈ pairs P, volume.real (tile P p.1 p.2)) ≤ 1 := by
  have h := integral_tiles hn (fun _ => 1) continuous_const
  simp only [setIntegral_const,smul_eq_mul,mul_one] at h
  rw [← h]
  exact (measureReal_mono (zonogon_subset P) square_compact.measure_lt_top.ne).trans
    (by rw [Measure.real_def,square_area,ENNReal.toReal_one])

lemma test_sum (P : Finset Pt) (f : Pt →ᵇ ℝ) :
    (∫ x, areaTest f x ∂(M P)) =
      ∑ p ∈ pairs P, ∫ _ in tile P p.1 p.2, f (base P p.1 p.2) := by
  rw [M,sample_integral,sum_div]
  apply sum_congr rfl
  intro p hp
  change gap (pairMark P p) * f (base P p.1 p.2) / _ = _
  rw [setIntegral_const,smul_eq_mul,gap_eq hp,tile_area hp]
  ring

lemma test_error (hn : 2 ≤ P.card) (hL : LineBound P L) (f : Pt →ᵇ ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hosc : ∀ x ∈ square, ∀ y ∈ square,
      dist x y ≤ L / (P.card:ℝ) → dist (f x) (f y) ≤ ε) :
    dist (∫ x in zonogon P, f x) (∫ x, areaTest f x ∂(M P)) ≤ ε := by
  rw [integral_tiles hn _ f.continuous,test_sum,Real.dist_eq,← sum_sub_distrib]
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ pairs P, ε * volume.real (tile P p.1 p.2) := by
      refine sum_le_sum fun p hp => ?_
      have hK := tile_compact hp
      rw [← integral_sub (f.continuous.continuousOn.integrableOn_compact hK)
        (integrableOn_const hK.measure_lt_top.ne),← Real.norm_eq_abs]
      apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
      intro x hx
      have hq : x ∈ square := zonogon_subset P ((tiling hn x).mpr ⟨_,_,hx⟩)
      have hb := base_mem P p.1 p.2
      rw [← dist_eq_norm]
      exact hosc _ hq _ ⟨⟨hb.1.1,hb.2.1⟩,hb.1.2,hb.2.2⟩ (mark_dist hL hx)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right hε (mass_areas hn)

lemma test_limit {A : ℕ → Finset Pt} (hL : ∀ n, LineBound (A n) L)
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (f : Pt →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, areaTest f x ∂(M (A n))) atTop (𝓝 (∫ x in Ω, f x)) := by
  apply (integral_zonogon hn f).congr_dist
  have hlim : Tendsto (fun n => L / ((A n).card:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hf⟩ := Metric.uniformContinuousOn_iff.mp
    (square_compact.uniformContinuousOn_of_continuous f.continuous.continuousOn) (ε/2) (by positivity)
  filter_upwards [hn.eventually (eventually_ge_atTop 2),hlim.eventually_lt_const hδ] with n hcard hδ'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact (test_error hcard (hL n) f (half_pos hε).le
    (fun x hx y hy he => (hf x hx y hy (he.trans_lt hδ')).le)).trans_lt (half_lt_self hε)


def gapDensity (x : PairMark) := ENNReal.ofReal (x.2.2 - x.2.1)

/-- The area identity (4.3) as equality of Borel measures, with the unmodified gap. -/
theorem area_identity {A : ℕ → Finset Pt} (hL : ∀ n, LineBound (A n) L)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    {μ : FiniteMeasure PairMark} (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 μ)) :
    ((μ : Measure PairMark).withDensity gapDensity).map Prod.fst = volume.restrict Ω := by
  let ρ (x : PairMark) := ENNReal.ofReal (gap x)
  have hρ : Measurable ρ := by unfold ρ gap; fun_prop
  have he : gapDensity =ᵐ[(μ : Measure PairMark)] ρ := by
    filter_upwards [ordered_ae (rank_marginal hn hμ)] with x hx
    have hl := sub_nonneg.mpr hx.2.1.le
    have hr := (sub_le_self x.2.2 hx.1.le).trans hx.2.2.le
    simp only [gapDensity,ρ,gap,max_eq_right hl,min_eq_right hr]
  rw [withDensity_congr_ae he]
  have hf : IsFiniteMeasure ((μ : Measure PairMark).withDensity ρ) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    calc
      _ ≤ ∫⁻ _ : PairMark, 1 ∂(μ : Measure PairMark) := by
        apply lintegral_mono
        exact fun x => (ENNReal.ofReal_le_ofReal (gap_bounds x).2).trans ENNReal.ofReal_one.le
      _ < ∞ := by rw [lintegral_one]; exact measure_lt_top _ _
  have hΩ : IsFiniteMeasure (volume.restrict Ω) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact (measure_mono omega_square).trans_lt square_compact.measure_lt_top
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hρ (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ρ,ENNReal.toReal_ofReal (gap_bounds _).1,smul_eq_mul]
  exact tendsto_nhds_unique (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (areaTest f))
    (test_limit hL hn f)

/-- All three spatial marginals are absolutely continuous, even relative to
Lebesgue measure restricted to the open region. -/
theorem spatial_ac {μ η : FiniteMeasure PairMark} {τ : FiniteMeasure TripleMark}
    (hr : (μ.map ranks : Measure Pt) = volume.restrict triangle)
    (ha : ((μ : Measure PairMark).withDensity gapDensity).map Prod.fst = volume.restrict Ω)
    (he : τ.map ends = η) (hle : (η : Measure PairMark) ≤ μ) :
    (μ : Measure PairMark).map Prod.fst ≪ volume.restrict Ω ∧
    (η : Measure PairMark).map Prod.fst ≪ volume.restrict Ω ∧
    (τ : Measure TripleMark).map Prod.fst ≪ volume.restrict Ω := by
  have h : (μ : Measure PairMark) ≪ (μ : Measure PairMark).withDensity gapDensity := by
    apply withDensity_absolutelyContinuous' (by unfold gapDensity; fun_prop)
    filter_upwards [ordered_ae hr] with x hx
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hx.2.1)).ne'
  have hμ := h.map (measurable_fst (α := Pt) (β := ℝ × ℝ))
  rw [ha] at hμ
  have hη := ((Measure.absolutelyContinuous_of_le hle).map measurable_fst).trans hμ
  refine ⟨hμ,hη,?_⟩
  rw [← he,FiniteMeasure.toMeasure_map,Measure.map_map measurable_fst ends_continuous.measurable] at hη
  exact hη

end
end BLBC.Sweep
