import Manuscript.Polar

/-! From the determinant on rectangles to the density on increasing
pairs. The two independent sets supply coordinates even when the
rectangle presentation does not assume additivity of its witness. -/
namespace BLBC.Sweep.Manuscript.Atoms
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 3000
variable {P : Measure Pt} [IsFiniteMeasure P] {T : Measure Triple} [IsFiniteMeasure T]
    {B L : ℝ≥0} {a s w : ℝ} {ρ : Measure ℝ} [IsFiniteMeasure ρ] {b : ℝ → Pt}

def V (ρ : Measure ℝ) (b : ℝ → Pt) (S : Set ℝ) := ∫ x in S, b x ∂ρ
def br (b : ℝ → Pt) (p : Pt) := det2 (b p.1) (b p.2)

structure Polar (P : Measure Pt) (ρ : Measure ℝ) (b : ℝ → Pt) : Prop where
  meas : Measurable b
  integrable : Integrable b ρ
  norm : ∀ x, (b x).1^2 + (b x).2^2 = 1
  rect : ∀ A C, MeasurableSet A → MeasurableSet C →
    P.real (A ×ˢ C) - P.real (C ×ˢ A) = det2 (V ρ b A) (V ρ b C)

theorem planar_polar (hp : Planar P) (ho : ∀ᵐ p ∂P, p.1 < p.2) (hne : P ≠ 0) :
    ∃ (ρ : Measure ℝ) (b : ℝ → Pt), IsFiniteMeasure ρ ∧ Polar P ρ b := by
  have : NeZero P := ⟨hne⟩
  obtain ⟨v,hv⟩ := hp
  obtain ⟨p,hp',hs⟩ := (ho.and (show ∀ᵐ p ∂P, p ∈ P.support from Measure.support_mem_ae)).exists
  obtain ⟨c,hc,hc'⟩ := exists_between hp'
  have hpos := (Measure.mem_support_iff_forall _).mp hs (Iio c ×ˢ Ioi c)
    ((isOpen_Iio.prod isOpen_Ioi).mem_nhds ⟨hc,hc'⟩)
  have hzero : P.real (Ioi c ×ˢ Iio c) = 0 :=
    real_zero_ae (ho.mono fun _ h h' => h.not_gt (lt_trans h'.2 h'.1))
  let d := det2 (v (Iio c)) (v (Ioi c))
  have hd : d ≠ 0 := by
    unfold d
    rw [← hv _ _ measurableSet_Iio measurableSet_Ioi,hzero,sub_zero]
    exact (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)).ne'
  let σ := signed P (ind (Iio c))
  let τ := d⁻¹ • signed P (ind (Ioi c))
  obtain ⟨ρ,b,hρ,hb,hi,hn,he⟩ := signed_density σ τ
  refine ⟨ρ,b,hρ,hb,hi,hn,?_⟩
  intro A D hA hD
  have hv' (S : Set ℝ) (hS : MeasurableSet S) :
      V ρ b S = (det2 (v S) (v (Iio c)), d⁻¹ * det2 (v S) (v (Ioi c))) := by
    rw [V,he S hS]
    unfold σ τ
    rw [VectorMeasure.smul_apply,smul_eq_mul,signed_apply (ind_test measurableSet_Iio) hS,
      signed_apply (ind_test measurableSet_Ioi) hS,bracket_ind hS measurableSet_Iio,
      bracket_ind hS measurableSet_Ioi,hv _ _ hS measurableSet_Iio,hv _ _ hS measurableSet_Ioi]
  rw [hv _ _ hA hD,hv' A hA,hv' D hD]
  simp only [det2]
  field_simp
  unfold d det2
  ring

lemma br_int (h : Polar P ρ b) : Integrable (br b) (ρ.prod ρ) :=
  (h.integrable.fst.mul_prod h.integrable.snd).sub (h.integrable.snd.mul_prod h.integrable.fst)

lemma br_measure (h : Polar P ρ b) :
    (ρ.prod ρ).withDensityᵥ (br b) = P.toSignedMeasure - (P.map Prod.swap).toSignedMeasure := by
  have e (A B : Set ℝ) (ha : MeasurableSet A) (hb : MeasurableSet B) :
      (ρ.prod ρ).withDensityᵥ (br b) (A ×ˢ B) =
        (P.toSignedMeasure - (P.map Prod.swap).toSignedMeasure) (A ×ˢ B) := by
    have hi := h.integrable
    rw [withDensityᵥ_apply (br_int h) (ha.prod hb),sub_apply,
      Measure.toSignedMeasure_apply_measurable (ha.prod hb),
      Measure.toSignedMeasure_apply_measurable (ha.prod hb),map_measureReal_apply
      measurable_swap (ha.prod hb),show Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A by ext x; exact and_comm,
      h.rect _ _ ha hb]
    unfold br det2 V
    rw [integral_sub (hi.fst.mul_prod hi.snd).integrableOn (hi.snd.mul_prod hi.fst).integrableOn,
      setIntegral_prod_mul (fun x => (b x).1) (fun x => (b x).2),
      setIntegral_prod_mul (fun x => (b x).2) (fun x => (b x).1),
      ← fst_integral hi.integrableOn,← snd_integral hi.integrableOn,← snd_integral hi.integrableOn,
      ← fst_integral hi.integrableOn]
  apply VectorMeasure.ext_of_generateFrom _ _ generateFrom_prod.symm isPiSystem_prod
  · rw [← univ_prod_univ]
    exact e _ _ MeasurableSet.univ MeasurableSet.univ
  · rintro _ ⟨A,hA,B,hB,rfl⟩
    exact e A B hA hB

theorem density (h : Polar P ρ b) (ho : ∀ᵐ p ∂P, p.1 < p.2)
    {S : Set Pt} (hS : MeasurableSet S) :
    (∫ p in S ∩ increasingPairs, br b p ∂ρ.prod ρ) = P.real S := by
  have ht : MeasurableSet {p : Pt | p.1 < p.2} := increasing_meas
  unfold increasingPairs
  rw [← withDensityᵥ_apply (br_int h) (hS.inter ht),br_measure h,sub_apply,
    Measure.toSignedMeasure_apply_measurable (hS.inter ht),
    Measure.toSignedMeasure_apply_measurable (hS.inter ht)]
  have he : S ∩ {p : Pt | p.1 < p.2} =ᵐ[P] S := by
    filter_upwards [ho] with p hp
    simp [hp]
  have hz : Prod.swap ⁻¹' (S ∩ {p : Pt | p.1 < p.2}) =ᵐ[P] (∅ : Set Pt) := by
    filter_upwards [ho] with p hp
    simp [hp.not_gt]
  simp only [measureReal_def,Measure.map_apply measurable_swap (hS.inter ht),
    measure_congr he,measure_congr hz,measure_empty,ENNReal.toReal_zero,sub_zero]


lemma nonnegative (h : Polar P ρ b) (ho : ∀ᵐ p ∂P, p.1 < p.2) :
    ∀ᵐ p ∂ρ.prod ρ, p.1 < p.2 → 0 ≤ br b p := by
  apply (ae_restrict_iff' increasing_meas).mp
  apply ae_nonneg_of_forall_setIntegral_nonneg (br_int h).integrableOn
  intro S hs _
  rw [Measure.restrict_restrict hs,density h ho hs]
  exact measureReal_nonneg

end
end BLBC.Sweep.Manuscript.Atoms
