import BLBC.Section5.Variation

/-! # Pages 11 and 12, Lemma 6.2 for an arbitrary finite vector measure.

Extend measures by zero outside the interval. The signed identity on
measurable rectangles says that the antisymmetrization of the ordered
pair measure is the determinant product of D with itself.
-/
noncomputable section
namespace BLBC.Submission
open MeasureTheory Set Sweep
open scoped NNReal

private lemma zero_pairing (u v w : Pt) (hn : det2 v w ≠ 0)
    (hv : det2 u v = 0) (hw : det2 u w = 0) : u = 0 := by
  apply Prod.ext
  · apply (mul_eq_zero.mp (show u.1 * det2 v w = 0 by
      unfold det2 at *
      linear_combination v.1 * hw - w.1 * hv)).resolve_right hn
  · apply (mul_eq_zero.mp (show u.2 * det2 v w = 0 by
      unfold det2 at *
      linear_combination v.2 * hw - w.2 * hv)).resolve_right hn

theorem lemma_6_2 (D : VectorMeasure ℝ Pt) [IsFiniteMeasure D.variation]
    (P : Measure Pt) [IsFiniteMeasure P] (hne : P ≠ 0)
    (T : Measure Triple) [IsFiniteMeasure T] (B L : ℝ≥0)
    (he : ∀ A C : Set ℝ, MeasurableSet A → MeasurableSet C →
      P.real (A ×ˢ C) - P.real (C ×ˢ A) = det2 (D A) (D C))
    (ho : ∀ᵐ p ∂P, p.1 < p.2) (ht : ∀ᵐ t ∂T, TripleOrder t)
    (h0 : P ≤ B • T.map outerRanks) (h1 : T.map leftRanks ≤ L • P)
    (h2 : T.map rightRanks ≤ L • P) : NoAtoms D.variation := by
  have : NeZero P := ⟨hne⟩
  have hp : Planar P := ⟨fun A => D A, he⟩
  have : NullSingletonClass P.fst := no_first_atom hp ho ht h0 h1 h2
  have : NullSingletonClass P.snd := no_second_atom hp ho ht h0 h1 h2
  obtain ⟨p,hp',hs⟩ := (ho.and (show ∀ᵐ p ∂P, p ∈ P.support from Measure.support_mem_ae)).exists
  obtain ⟨c,hc,hc'⟩ := exists_between hp'
  have hpos := (Measure.mem_support_iff_forall _).mp hs (Iio c ×ˢ Ioi c)
    ((isOpen_Iio.prod isOpen_Ioi).mem_nhds ⟨hc,hc'⟩)
  have hzero : P.real (Ioi c ×ˢ Iio c) = 0 :=
    real_zero_ae (ho.mono fun q h h' => h.not_gt (lt_trans h'.2 h'.1))
  have hn : det2 (D (Iio c)) (D (Ioi c)) ≠ 0 := by
    rw [← he _ _ measurableSet_Iio measurableSet_Ioi, hzero, sub_zero]
    exact (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)).ne'
  refine @noAtoms_real D.variation _ ?_
  constructor
  intro a
  have ha : P (Prod.fst ⁻¹' {a}) = 0 := by
    rw [← Measure.fst_apply (measurableSet_singleton a),measure_singleton]
  have hb : P (Prod.snd ⁻¹' {a}) = 0 := by
    rw [← Measure.snd_apply (measurableSet_singleton a),measure_singleton]
  have hz (A : Set ℝ) (hm : MeasurableSet A) : det2 (D {a}) (D A) = 0 := by
    have h₁ : P ({a} ×ˢ A) = 0 := measure_mono_null (fun _ h => h.1) ha
    have h₂ : P (A ×ˢ {a}) = 0 := measure_mono_null (fun _ h => h.2) hb
    rw [← he _ _ (measurableSet_singleton a) hm, measureReal_def, measureReal_def, h₁,h₂,sub_self]
  rw [VectorMeasure.variation_apply_singleton,
    zero_pairing _ _ _ hn (hz _ measurableSet_Iio) (hz _ measurableSet_Ioi), eNorm_zero]

end BLBC.Submission

#print axioms BLBC.Submission.lemma_6_2
