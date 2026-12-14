import Manuscript.Witness

/-! §6.3. Integrate the pointwise Plücker bound at the fixed witness.
Using (s,r) removes the null portion below s. Partners of zero density
contribute zero and do not have to be removed from this interval. -/
namespace BLBC.Sweep.Manuscript.Atoms
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 3000
variable {P : Measure Pt} [IsFiniteMeasure P] {T : Measure Triple} [IsFiniteMeasure T]
    {B L : ℝ≥0} {a s w : ℝ} {ρ : Measure ℝ} [IsFiniteMeasure ρ] {b : ℝ → Pt}

theorem window_upper (h : Polar P ρ b) (ho : ∀ᵐ p ∂P, p.1 < p.2)
    (a w : ℝ) (hw : ∀ᵐ x ∂ρ, x < w → 0 ≤ det2 (b x) (b w))
    {E : Set ℝ} (he : MeasurableSet E) (ha : E ⊆ Ioi a) (he' : E ⊆ Iio w) :
    P.real (E ×ˢ E) * row ρ b a w ≤ ρ.real E * P.real ({a} ×ˢ E) := by
  let S := E ×ˢ E
  have hs : MeasurableSet S := he.prod he
  let F := fun p : Pt => (1:ℝ) * row ρ b a p.2
  have hi : Integrable F (ρ.prod ρ) := (integrable_const _).mul_prod (row_int h a)
  have hn := row_nonneg h ho a
  have hu : ∀ᵐ p ∂ρ.prod ρ, p ∈ S → 0 ≤ F p ∧ br b p * row ρ b a w ≤ F p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn,
      Measure.quasiMeasurePreserving_snd.ae hn,Measure.quasiMeasurePreserving_snd.ae hw]
      with p hz hy hyw hp
    rw [show F p = row ρ b a p.2 from one_mul _]
    exact ⟨hy (ha hp.2),det2_lemma53 (h.norm p.1) (h.norm w)
      (hy (ha hp.2)) (hz (ha hp.1)) (hyw (he' hp.2))⟩
  rw [← density h ho hs,← integral_mul_const]
  calc
    _ ≤ ∫ p in S ∩ increasingPairs, F p ∂ρ.prod ρ := by
      refine integral_mono_ae ((br_int h).integrableOn.mul_const _) hi.integrableOn ?_
      filter_upwards [ae_restrict_mem (hs.inter increasing_meas),ae_restrict_of_ae hu] with p hp hu
      exact (hu hp.1).2
    _ ≤ ∫ p in S, F p ∂ρ.prod ρ := by
      refine setIntegral_mono_set hi.integrableOn ?_ ?_
      · filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae hu] with p hp hu
        exact (hu hp).1
      · exact .of_forall fun _ hp => hp.1
    _ = _ := by
      unfold F S
      rw [setIntegral_prod_mul (fun _ : ℝ => (1:ℝ)) (row ρ b a),row_mass h ho he ha,
        setIntegral_const,smul_eq_mul,mul_one]

lemma shrinking (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hsw : s < w)
    {C δ : ℝ} (hd : 0 < δ) :
    ∃ r ∈ Ioo s w, C * ρ.real (Ioo s r) < δ := by
  obtain ⟨r,hr,hmem,ht⟩ := exists_seq_strictAnti_tendsto' hsw
  let S := fun n => Ioo s (r n)
  have hm : Antitone S := fun i j hij _ h => ⟨h.1,h.2.trans_le (hr.antitone hij)⟩
  have he : (⋂ n, S n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    have h := mem_iInter.mp hp
    obtain ⟨n,hn⟩ := (ht.eventually_lt_const (h 0).1).exists
    exact hn.not_gt (h n).2
  have hlim := tendsto_measure_iInter_atTop (μ := ρ)
    (fun n => measurableSet_Ioo.nullMeasurableSet) hm
    ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at hlim
  have hzero : Tendsto (fun n => C * ρ.real (S n)) atTop (𝓝 (C * (0:ℝ≥0∞).toReal)) :=
    tendsto_const_nhds.mul ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim)
  rw [ENNReal.toReal_zero,mul_zero] at hzero
  obtain ⟨n,hn⟩ := (hzero.eventually_lt_const hd).exists
  exact ⟨r n,hmem n,hn⟩


theorem no_first_atom (hp : Planar P) (ho : ∀ᵐ p ∂P, p.1 < p.2)
    (ht : ∀ᵐ t ∂T, TripleOrder t) (h0 : P ≤ B • T.map outerRanks)
    (h1 : T.map leftRanks ≤ L • P) (h2 : T.map rightRanks ≤ L • P) :
    NullSingletonClass P.fst := by
  constructor
  intro a
  by_contra ha
  have hne : P ≠ 0 := by intro h; simp [h] at ha
  obtain ⟨ρ,b,hρ,h⟩ := planar_polar hp ho hne
  obtain ⟨s,has,hs,hedge⟩ := bottom_partner ho ha
  have he := strict_edge ht h0 h1 hedge
  obtain ⟨⟨u,hsu,hu⟩,hpos⟩ := partner_windows hs he
  obtain ⟨w,hsw,hw,hgood⟩ := witness h ho has hsu hu
  obtain ⟨r,⟨hsr,hrw⟩,hlt⟩ := shrinking ρ hsw (C := (B:ℝ)*L) hw
  have hu' := window_upper h ho a w hgood (measurableSet_Ioo (a := s) (b := r))
    (fun _ hx => has.trans_lt hx.1) (fun _ hx => hx.2.trans hrw)
  have hl := window_lower ht h0 h1 h2 he r
  apply hlt.not_ge
  apply le_of_mul_le_mul_right _ (hpos r hsr)
  rw [mul_comm (row ρ b a w),mul_assoc]
  refine (mul_le_mul_of_nonneg_right hl hw.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu' (mul_nonneg B.coe_nonneg L.coe_nonneg)

end
end BLBC.Sweep.Manuscript.Atoms
