import BLBC.Section6.Push

/-!
# Passing diffuseness from endpoints to the whole rank measure

Positive mass in an open square supplies two independent values of D.
If neither endpoint visits a set in that interval, every measurable
subset of it has zero determinant against both values, hence zero D.
-/
namespace BLBC.Sweep
open MeasureTheory Filter Set Topology
noncomputable section

variable {P : Measure Pt} [IsFiniteMeasure P] {x y : ℝ}

theorem window_spans (hr : Rectangles P) (ho : ∀ᵐ p ∂P, p.1 < p.2)
    (hp : 0 < P (window x y)) :
    ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧ A ⊆ Ioo x y ∧ B ⊆ Ioo x y ∧
      0 < det2 (onSet P A) (onSet P B) := by
  have hsup : ∀ᵐ p ∂P, p ∈ P.support := Measure.support_mem_ae
  have hfreq : ∃ᵐ p ∂P, p ∈ window x y := frequently_ae_iff.mpr hp.ne'
  obtain ⟨p,hp',ho',hs⟩ := (hfreq.and_eventually (ho.and hsup)).exists
  obtain ⟨z,h₁,h₂⟩ := exists_between ho'
  let A := Ioo x z
  let C := Ioo z y
  have hm : 0 < P (A ×ˢ C) := (Measure.mem_support_iff_forall p).mp hs _
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨hp'.1.1,h₁⟩,h₂,hp'.2.2⟩)
  have hz : P.real (C ×ˢ A) = 0 := by
    apply real_zero_ae
    filter_upwards [ho] with q hq h
    exact hq.not_gt (h.2.2.trans h.1.1)
  refine ⟨A,C,measurableSet_Ioo,measurableSet_Ioo,
    Ioo_subset_Ioo_right (h₂.trans hp'.2.2).le,Ioo_subset_Ioo_left (hp'.1.1.trans h₁).le,?_⟩
  rw [← hr A C measurableSet_Ioo measurableSet_Ioo,hz,sub_zero]
  exact ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)

theorem window_null (hr : Rectangles P) (ho : ∀ᵐ p ∂P, p.1 < p.2)
    (hp : 0 < P (window x y)) {S : Set ℝ} (hs : MeasurableSet S)
    (h₁ : (P.restrict (window x y)).fst S = 0) (h₂ : (P.restrict (window x y)).snd S = 0) :
    (rho P).restrict (Ioo x y) S = 0 := by
  obtain ⟨A,B,ha,hb,hA,hB,hd⟩ := window_spans hr ho hp
  rw [Measure.fst_apply hs,Measure.restrict_apply (measurable_fst hs)] at h₁
  rw [Measure.snd_apply hs,Measure.restrict_apply (measurable_snd hs)] at h₂
  rw [Measure.restrict_apply hs]
  apply (VectorMeasure.variation_apply_eq_zero (hs.inter measurableSet_Ioo)).mpr
  intro U hu hm
  have h {V : Set ℝ} (hv : MeasurableSet V) (hi : V ⊆ Ioo x y) :
      det2 (onSet P V) (onSet P U) = 0 := by
    have hvu : P (V ×ˢ U) = 0 := by
      apply measure_mono_null _ h₂
      exact fun _ h => ⟨(hu h.2).1,hi h.1,(hu h.2).2⟩
    have huv : P (U ×ˢ V) = 0 := by
      apply measure_mono_null _ h₁
      exact fun _ h => ⟨(hu h.1).1,(hu h.1).2,hi h.2⟩
    rw [← hr _ _ hv hm,measureReal_def,measureReal_def,hvu,huv,sub_self]
  exact eq_zero_of_det2 hd.ne' (h ha hA) (h hb hB)

theorem diffuse_of_endpoints (hr : Rectangles P) (ho : ∀ᵐ p ∂P, p.1 < p.2)
    (hp : 0 < P (window x y)) {f : ℝ → ℝ} (hf : Measurable f)
    (hfst : NullSingletonClass ((P.restrict (window x y)).map (mapRanks f)).fst)
    (hsnd : NullSingletonClass ((P.restrict (window x y)).map (mapRanks f)).snd) :
    NullSingletonClass (((rho P).restrict (Ioo x y)).map f) := by
  constructor
  intro a
  rw [Measure.map_apply hf (measurableSet_singleton a)]
  apply window_null hr ho hp (hf (measurableSet_singleton a))
  · have he := hfst.measure_singleton a
    rw [Measure.fst_apply (measurableSet_singleton a),
      Measure.map_apply (mapRanks_meas hf) (measurable_fst (measurableSet_singleton a))] at he
    rw [Measure.fst_apply (hf (measurableSet_singleton a))]
    exact he
  · have he := hsnd.measure_singleton a
    rw [Measure.snd_apply (measurableSet_singleton a),
      Measure.map_apply (mapRanks_meas hf) (measurable_snd (measurableSet_singleton a))] at he
    rw [Measure.snd_apply (hf (measurableSet_singleton a))]
    exact he

end
end BLBC.Sweep
