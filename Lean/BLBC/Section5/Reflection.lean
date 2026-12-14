import BLBC.Section5.FirstAtom

/-!
# Rank reversal and exclusion of a point mass at the second endpoint
-/
namespace BLBC.Sweep
open MeasureTheory Filter
open scoped NNReal
noncomputable section

def flipRank (x : ℝ) := 1-x
def flipPair (p : Pt) : Pt := (flipRank p.2,flipRank p.1)
def flipTriple (t : Triple) : Triple := (flipRank t.2.2,flipRank t.2.1,flipRank t.1)

lemma flipRank_meas : Measurable flipRank := by unfold flipRank; fun_prop
lemma flipPair_meas : Measurable flipPair := by unfold flipPair flipRank; fun_prop
lemma flipTriple_meas : Measurable flipTriple := by unfold flipTriple flipRank; fun_prop

variable {P : Measure Pt} {T : Measure Triple} {B L : ℝ≥0}

lemma Planar.flip (hp : Planar P) : Planar (P.map flipPair) := by
  obtain ⟨v,hv⟩ := hp
  refine ⟨fun S => (v (flipRank ⁻¹' S)).swap,?_⟩
  intro A C ha hc
  have h (A C : Set ℝ) : flipPair ⁻¹' (A ×ˢ C) = (flipRank ⁻¹' C) ×ˢ (flipRank ⁻¹' A) := by
    ext p
    exact and_comm
  rw [map_measureReal_apply flipPair_meas (ha.prod hc),map_measureReal_apply flipPair_meas (hc.prod ha),
    h,h,hv _ _ (flipRank_meas hc) (flipRank_meas ha)]
  simp only [det2,Prod.fst_swap,Prod.snd_swap]
  ring

lemma flip_order (ho : ∀ᵐ p ∂P, p.1 < p.2) : ∀ᵐ p ∂P.map flipPair, p.1 < p.2 := by
  apply (ae_map_iff flipPair_meas.aemeasurable (measurableSet_lt measurable_fst measurable_snd)).mpr
  exact ho.mono fun _ h => sub_lt_sub_left h _

lemma flip_triple_order (ht : ∀ᵐ t ∂T, TripleOrder t) :
    ∀ᵐ t ∂T.map flipTriple, TripleOrder t := by
  apply (ae_map_iff flipTriple_meas.aemeasurable tripleOrder_meas).mpr
  filter_upwards [ht] with t h
  exact ⟨sub_pos.mpr h.2.2.2,sub_lt_sub_left h.2.2.1 _,sub_lt_sub_left h.2.1 _,
    sub_lt_self _ h.1⟩

lemma flip_outer (h : P ≤ B • T.map outerRanks) :
    P.map flipPair ≤ B • (T.map flipTriple).map outerRanks := by
  have h' := Measure.map_mono h flipPair_meas
  rw [Measure.map_smul _ flipPair_meas.aemeasurable,Measure.map_map flipPair_meas outer_meas] at h'
  rw [Measure.map_map outer_meas flipTriple_meas]
  exact h'

lemma flip_left (h : T.map rightRanks ≤ L • P) :
    (T.map flipTriple).map leftRanks ≤ L • P.map flipPair := by
  have h' := Measure.map_mono h flipPair_meas
  rw [Measure.map_smul _ flipPair_meas.aemeasurable,Measure.map_map flipPair_meas right_meas] at h'
  rw [Measure.map_map left_meas flipTriple_meas]
  exact h'

lemma flip_right (h : T.map leftRanks ≤ L • P) :
    (T.map flipTriple).map rightRanks ≤ L • P.map flipPair := by
  have h' := Measure.map_mono h flipPair_meas
  rw [Measure.map_smul _ flipPair_meas.aemeasurable,Measure.map_map flipPair_meas left_meas] at h'
  rw [Measure.map_map right_meas flipTriple_meas]
  exact h'

theorem no_second_atom [IsFiniteMeasure P] [IsFiniteMeasure T] (hp : Planar P)
    (ho : ∀ᵐ p ∂P, p.1 < p.2) (ht : ∀ᵐ t ∂T, TripleOrder t)
    (h0 : P ≤ B • T.map outerRanks) (h1 : T.map leftRanks ≤ L • P)
    (h2 : T.map rightRanks ≤ L • P) : NullSingletonClass P.snd := by
  have hf := no_first_atom hp.flip (flip_order ho) (flip_triple_order ht)
    (flip_outer h0) (flip_left h2) (flip_right h1)
  constructor
  intro y
  have he := measure_singleton (μ := (P.map flipPair).fst) (flipRank y)
  rw [Measure.fst_apply (measurableSet_singleton _),
    Measure.map_apply flipPair_meas (measurable_fst (measurableSet_singleton _))] at he
  rw [Measure.snd_apply (measurableSet_singleton _)]
  apply measure_mono_null _ he
  intro p hp
  exact congrArg flipRank (show p.2 = y from hp)

end
end BLBC.Sweep
