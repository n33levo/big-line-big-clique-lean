import BLBC.Section6.Columns

/-! Page 12. Sample the middle rank a second time, conditional on the
old left pair. Multiplying the finite first law by a positive normalizing
constant does not change its almost everywhere statements. -/
namespace BLBC.Sweep.Manuscript
open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped NNReal
noncomputable section

def reorder (t : Triple) : Pt × ℝ := (outerRanks t,t.2.1)
def unpack (q : Pt × ℝ) : Triple := (q.1.1,q.2,q.1.2)
lemma reorder_meas : Measurable reorder := outer_meas.prodMk (by fun_prop)
lemma unpack_meas : Measurable unpack := by unfold unpack; fun_prop

variable {P : Measure Pt} {T : Measure Triple} {B L : ℝ≥0}

lemma double_sample [IsFiniteMeasure T]
    (h0 : P ≤ B • T.map outerRanks) (h1 : T.map leftRanks ≤ L • P)
    {E : Set Triple} (hm : MeasurableSet E) (he : ∀ᵐ t ∂T, t ∈ E) :
    ∀ᵐ t ∂T, ∀ᵐ z ∂(T.map reorder).condKernel (leftRanks t),
      (t.1,z,t.2.1) ∈ E := by
  let Q := T.map reorder
  have hq : Q.fst = T.map outerRanks := by
    unfold Q
    rw [Measure.fst,Measure.map_map measurable_fst reorder_meas]; rfl
  have h : ∀ᵐ p ∂Q.fst, ∀ᵐ z ∂Q.condKernel p, unpack (p,z) ∈ E := by
    apply Measure.ae_ae_of_ae_compProd (p := fun q => unpack q ∈ E)
    rw [Measure.disintegrate]
    exact (ae_map_iff reorder_meas.aemeasurable (unpack_meas hm)).mpr he
  rw [hq] at h
  exact lift_null left_meas h1 ((Measure.absolutelyContinuous_of_le_smul h0).ae_le h)

lemma inner_square_ae [IsFiniteMeasure T] (ht : ∀ᵐ t ∂T, TripleOrder t)
    (h0 : P ≤ B • T.map outerRanks) (h1 : T.map leftRanks ≤ L • P)
    (h2 : T.map rightRanks ≤ L • P) :
    ∀ᵐ t ∂T, 0 < P (Ioo t.1 t.2.2 ×ˢ Ioo t.1 t.2.2) := by
  let E := {u : Triple | u.1 < u.2.1 ∧ u.2.1 < u.2.2 ∧ rightRanks u ∈ P.support}
  have hm : MeasurableSet E := by
    unfold E
    rw [Set.ofPred_and,Set.ofPred_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (right_meas P.isClosed_support.measurableSet))
  have he : ∀ᵐ u ∂T, u ∈ E := by
    filter_upwards [ht,lift_null right_meas h2 (Measure.support_mem_ae (μ := P))] with u hu hs
    exact ⟨hu.2.1,hu.2.2.1,hs⟩
  filter_upwards [ht,double_sample h0 h1 hm he] with t ho h
  obtain ⟨z,hz,hz',hs⟩ := h.exists
  apply (Measure.mem_support_iff_forall _).mp hs
  exact (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
    ⟨⟨hz,lt_trans hz' ho.2.2.1⟩,⟨ho.2.1,ho.2.2.1⟩⟩


end
end BLBC.Sweep.Manuscript
