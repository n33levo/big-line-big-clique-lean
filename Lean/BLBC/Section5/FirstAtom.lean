import BLBC.Section5.Endpoint

/-!
# Exclusion of a point mass at the first endpoint
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

variable {P : Measure Pt} [IsFiniteMeasure P] {T : Measure Triple} [IsFiniteMeasure T]
    {B L : ℝ≥0} {a s w : ℝ}

lemma window_lower (ht : ∀ᵐ t ∂T, TripleOrder t) (h0 : P ≤ B • T.map outerRanks)
    (h1 : T.map leftRanks ≤ L • P) (h2 : T.map rightRanks ≤ L • P)
    (he : ∀ᵐ p ∂P, p.1 = a → s < p.2) (r : ℝ) :
    P.real ({a} ×ˢ Ioo s r) ≤ (B:ℝ) * L * P.real (Ioo s r ×ˢ Ioo s r) := by
  have hc : outerRanks ⁻¹' ({a} ×ˢ Ioo s r) ≤ᵐ[T] rightRanks ⁻¹' (Ioo s r ×ˢ Ioo s r) := by
    filter_upwards [ht,lift_null left_meas h1 he] with t ht' hs h
    exact ⟨⟨hs h.1,ht'.2.2.1.trans h.2.2⟩,h.2⟩
  have hb := real_le_of_le h0 ({a} ×ˢ Ioo s r)
  have hl := real_le_of_le h2 (Ioo s r ×ˢ Ioo s r)
  rw [real_smul,map_measureReal_apply outer_meas
    ((measurableSet_singleton _).prod measurableSet_Ioo)] at hb
  rw [real_smul,map_measureReal_apply right_meas
    (measurableSet_Ioo.prod measurableSet_Ioo)] at hl
  rw [mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left ((real_mono_ae hc).trans hl) B.coe_nonneg)

omit [IsFiniteMeasure T] in
lemma small_window (P : Measure Pt) [IsFiniteMeasure P] (hsw : s < w)
    {C δ : ℝ} (hd : 0 < δ) :
    ∃ r ∈ Ioo s w, C * P.real (Ioo s r ×ˢ Ioi w) < δ := by
  obtain ⟨r,hr,hmem,ht⟩ := exists_seq_strictAnti_tendsto' hsw
  let S := fun n => Ioo s (r n) ×ˢ Ioi w
  have hm : Antitone S := fun i j hij _ h => ⟨⟨h.1.1,h.1.2.trans_le (hr.antitone hij)⟩,h.2⟩
  have he : (⋂ n, S n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    have h := mem_iInter.mp hp
    obtain ⟨n,hn⟩ := (ht.eventually_lt_const (h 0).1.1).exists
    exact hn.not_gt (h n).1.2
  have hlim := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (measurableSet_Ioo.prod measurableSet_Ioi).nullMeasurableSet) hm
    ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at hlim
  have hzero : Tendsto (fun n => C * P.real (S n)) atTop (𝓝 (C * (0:ℝ≥0∞).toReal)) :=
    tendsto_const_nhds.mul ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim)
  rw [ENNReal.toReal_zero,mul_zero] at hzero
  obtain ⟨n,hn⟩ := (hzero.eventually_lt_const hd).exists
  exact ⟨r n,hmem n,hn⟩

/-- A positive mass at a first endpoint would give, for every window,
a lower bound contradicting continuity of the measure from above. -/
theorem no_first_atom (hp : Planar P) (ho : ∀ᵐ p ∂P, p.1 < p.2)
    (ht : ∀ᵐ t ∂T, TripleOrder t) (h0 : P ≤ B • T.map outerRanks)
    (h1 : T.map leftRanks ≤ L • P) (h2 : T.map rightRanks ≤ L • P) :
    NullSingletonClass P.fst := by
  constructor
  intro a
  by_contra ha
  obtain ⟨s,has,hs,hedge⟩ := bottom_partner ho ha
  have he := strict_edge ht h0 h1 hedge
  obtain ⟨⟨w,hsw,hw⟩,hpos⟩ := partner_windows hs he
  obtain ⟨r,⟨hsr,hrw⟩,hlt⟩ := small_window P hsw (C := (B:ℝ)*L) hw
  have hu := plucker_upper hp ho (measurableSet_singleton a) (measurableSet_Ioo (a := s) (b := r))
    (measurableSet_Ioi (a := w))
    (fun x hx y hy => (mem_singleton_iff.mp hx).trans_lt (has.trans_lt (hsw.trans hy)))
    (fun x hx y hy => (mem_singleton_iff.mp hx).trans_lt (has.trans_lt hy.1))
    (fun x hx y hy => hx.2.trans (hrw.trans hy))
  have hl := window_lower ht h0 h1 h2 he r
  let C := (B:ℝ)*L
  have h : P.real ({a} ×ˢ Ioi w) * P.real ({a} ×ˢ Ioo s r) ≤
      C * P.real (Ioo s r ×ˢ Ioi w) * P.real ({a} ×ˢ Ioo s r) := by
    calc
      _ ≤ P.real ({a} ×ˢ Ioi w) * (C * P.real (Ioo s r ×ˢ Ioo s r)) :=
        mul_le_mul_of_nonneg_left hl hw.le
      _ = C * (P.real ({a} ×ˢ Ioi w) * P.real (Ioo s r ×ˢ Ioo s r)) := by ring
      _ ≤ C * (P.real (Ioo s r ×ˢ Ioi w) * P.real ({a} ×ˢ Ioo s r)) :=
        mul_le_mul_of_nonneg_left hu (mul_nonneg B.coe_nonneg L.coe_nonneg)
      _ = _ := (mul_assoc _ _ _).symm
  exact hlt.not_ge (le_of_mul_le_mul_right h (hpos r hsr))

end
end BLBC.Sweep
