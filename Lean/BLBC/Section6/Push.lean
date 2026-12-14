import BLBC.Section6.Columns

/-!
# Restriction to an interval and change of rank variable

The second use of atom exclusion needs only strict comparisons on sampled
pairs. The two adjacent marginal bounds transfer those comparisons to the
middle rank, without any absolute continuity of triples against a product.
-/
namespace BLBC.Sweep
open MeasureTheory Filter Set
open scoped NNReal
noncomputable section

def mapRanks (f : ℝ → ℝ) : Pt → Pt := Prod.map f f
def mapTriple (f : ℝ → ℝ) : Triple → Triple := Prod.map f (Prod.map f f)

variable {P : Measure Pt} {T : Measure Triple} {B L : ℝ≥0} {f : ℝ → ℝ} {x y : ℝ}

lemma mapRanks_meas (hf : Measurable f) : Measurable (mapRanks f) := hf.prodMap hf
lemma mapTriple_meas (hf : Measurable f) : Measurable (mapTriple f) := hf.prodMap (hf.prodMap hf)

lemma Planar.relabel (hp : Planar P) {I : Set ℝ} (hi : MeasurableSet I) (hf : Measurable f) :
    Planar ((P.restrict (I ×ˢ I)).map (mapRanks f)) := by
  obtain ⟨v,hv⟩ := hp
  refine ⟨fun S => v ((f ⁻¹' S) ∩ I),?_⟩
  intro A C ha hc
  have h (A C : Set ℝ) : mapRanks f ⁻¹' (A ×ˢ C) = (f ⁻¹' A) ×ˢ (f ⁻¹' C) := rfl
  rw [map_measureReal_apply (mapRanks_meas hf) (ha.prod hc),
    map_measureReal_apply (mapRanks_meas hf) (hc.prod ha),h,h,
    measureReal_restrict_apply ((hf ha).prod (hf hc)),
    measureReal_restrict_apply ((hf hc).prod (hf ha)),prod_inter_prod,prod_inter_prod]
  exact hv _ _ ((hf ha).inter hi) ((hf hc).inter hi)

lemma restrict_outer {S : Set Pt} (hs : MeasurableSet S) (h0 : P ≤ B • T.map outerRanks) :
    P.restrict S ≤ B • (T.restrict (outerRanks ⁻¹' S)).map outerRanks := by
  have h := Measure.restrict_mono_measure h0 S
  rwa [Measure.restrict_smul,Measure.restrict_map outer_meas hs] at h

lemma restrict_adj {S : Set Pt} (hs : MeasurableSet S) {u : Triple → Pt} (hu : Measurable u)
    (h : T.map u ≤ L • P) (hi : outerRanks ⁻¹' S ≤ᵐ[T] u ⁻¹' S) :
    (T.restrict (outerRanks ⁻¹' S)).map u ≤ L • P.restrict S := by
  have hr := Measure.restrict_mono_measure h S
  rw [Measure.restrict_smul,Measure.restrict_map hu hs] at hr
  exact (Measure.map_mono (Measure.restrict_mono' hi le_rfl) hu).trans hr

def window (x y : ℝ) := Ioo x y ×ˢ Ioo x y

lemma window_meas (x y : ℝ) : MeasurableSet (window x y) := measurableSet_Ioo.prod measurableSet_Ioo

lemma restricted_adj (ht : ∀ᵐ t ∂T, TripleOrder t)
    (h1 : T.map leftRanks ≤ L • P) (h2 : T.map rightRanks ≤ L • P) (x y : ℝ) :
    (T.restrict (outerRanks ⁻¹' window x y)).map leftRanks ≤ L • P.restrict (window x y) ∧
    (T.restrict (outerRanks ⁻¹' window x y)).map rightRanks ≤ L • P.restrict (window x y) := by
  constructor
  · apply restrict_adj (window_meas x y) left_meas h1
    filter_upwards [ht] with t h hi
    exact ⟨hi.1,hi.1.1.trans h.2.1,h.2.2.1.trans hi.2.2⟩
  · apply restrict_adj (window_meas x y) right_meas h2
    filter_upwards [ht] with t h hi
    exact ⟨⟨hi.1.1.trans h.2.1,h.2.2.1.trans hi.2.2⟩,hi.2⟩

lemma map_outer (hf : Measurable f) (h0 : P ≤ B • T.map outerRanks) :
    P.map (mapRanks f) ≤ B • (T.map (mapTriple f)).map outerRanks := by
  have h := Measure.map_mono h0 (mapRanks_meas hf)
  rw [Measure.map_smul _ (mapRanks_meas hf).aemeasurable,Measure.map_map (mapRanks_meas hf)
    outer_meas] at h
  rw [Measure.map_map outer_meas (mapTriple_meas hf)]
  exact h

lemma map_adj (hf : Measurable f) {u : Triple → Pt} (hu : Measurable u)
    (he : u ∘ mapTriple f = mapRanks f ∘ u) (h : T.map u ≤ L • P) :
    (T.map (mapTriple f)).map u ≤ L • P.map (mapRanks f) := by
  have h' := Measure.map_mono h (mapRanks_meas hf)
  rw [Measure.map_smul _ (mapRanks_meas hf).aemeasurable,Measure.map_map (mapRanks_meas hf) hu] at h'
  rw [Measure.map_map hu (mapTriple_meas hf),he]
  exact h'

lemma map_strict (hf : Measurable f)
    (ho : ∀ᵐ p ∂P, 0 < f p.1 ∧ f p.1 < f p.2 ∧ f p.2 < 1)
    (h1 : T.map leftRanks ≤ L • P) (h2 : T.map rightRanks ≤ L • P) :
    (∀ᵐ p ∂P.map (mapRanks f), p.1 < p.2) ∧
      ∀ᵐ t ∂T.map (mapTriple f), TripleOrder t := by
  constructor
  · apply (ae_map_iff (mapRanks_meas hf).aemeasurable
      (measurableSet_lt measurable_fst measurable_snd)).mpr
    exact ho.mono fun _ h => h.2.1
  · apply (ae_map_iff (mapTriple_meas hf).aemeasurable tripleOrder_meas).mpr
    filter_upwards [lift_null left_meas h1 ho,lift_null right_meas h2 ho] with t h h'
    exact ⟨h.1,h.2.1,h'.2.1,h'.2.2⟩

theorem push_diffuse [IsFiniteMeasure P] [IsFiniteMeasure T] (hp : Planar P)
    (ht : ∀ᵐ t ∂T, TripleOrder t) (h0 : P ≤ B • T.map outerRanks)
    (h1 : T.map leftRanks ≤ L • P) (h2 : T.map rightRanks ≤ L • P)
    (hf : Measurable f)
    (ho : ∀ᵐ p ∂P.restrict (window x y), 0 < f p.1 ∧ f p.1 < f p.2 ∧ f p.2 < 1) :
    NullSingletonClass ((P.restrict (window x y)).map (mapRanks f)).fst ∧
    NullSingletonClass ((P.restrict (window x y)).map (mapRanks f)).snd := by
  obtain ⟨hl,hr⟩ := restricted_adj ht h1 h2 x y
  obtain ⟨hP,hT⟩ := map_strict hf ho hl hr
  have h := atom_exclusion (hp.relabel measurableSet_Ioo hf) hP hT
    (map_outer hf (restrict_outer (window_meas x y) h0))
    (map_adj hf left_meas rfl hl) (map_adj hf right_meas rfl hr)
  exact ⟨h.1,h.2.1⟩

end
end BLBC.Sweep
