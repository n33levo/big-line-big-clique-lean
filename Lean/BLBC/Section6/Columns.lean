import BLBC.Section6.Typical

/-!
# Choosing three typical ranks

A triple already has the three strict determinant signs since each of
its pair projections is dominated by the pair measure. To see that the
open interval contains pair mass, transfer an assertion about rational
windows from the outer projection to the left projection.
-/
namespace BLBC.Sweep
open MeasureTheory Filter Set Topology
open scoped NNReal
noncomputable section

def innerMass (P : Measure Pt) (p : Pt) : Prop :=
  ∀ b : ℚ, p.2 < b → ∃ a : ℚ, p.1 < a ∧ 0 < P (Ioo (a:ℝ) b ×ˢ Ioo (a:ℝ) b)

lemma innerMass_meas (P : Measure Pt) : MeasurableSet {p | innerMass P p} := by
  unfold innerMass
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro b
  apply MeasurableSet.imp (measurableSet_lt measurable_snd measurable_const)
  rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro a
  rw [ofPred_and]
  exact (measurableSet_lt measurable_fst measurable_const).inter (MeasurableSet.const _)

variable {P : Measure Pt} {T : Measure Triple} {B L : ℝ≥0}

lemma innerMass_ae (ht : ∀ᵐ t ∂T, TripleOrder t)
    (h0 : P ≤ B • T.map outerRanks) (h2 : T.map rightRanks ≤ L • P) :
    ∀ᵐ p ∂P, innerMass P p := by
  apply (Measure.absolutelyContinuous_of_le_smul h0).ae_le
  apply (ae_map_iff outer_meas.aemeasurable (innerMass_meas P)).mpr
  have hsup : ∀ᵐ p ∂P, p ∈ P.support := Measure.support_mem_ae
  filter_upwards [ht,lift_null right_meas h2 hsup] with t h hs b hb
  obtain ⟨a,h₁,h₂⟩ := exists_rat_btwn h.2.1
  refine ⟨a,h₁,(Measure.mem_support_iff_forall _).mp hs _
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ?_)⟩
  exact ⟨⟨h₂,h.2.2.1.trans hb⟩,⟨h₂.trans h.2.2.1,hb⟩⟩

lemma inner_square_ae (ht : ∀ᵐ t ∂T, TripleOrder t)
    (h0 : P ≤ B • T.map outerRanks) (h1 : T.map leftRanks ≤ L • P)
    (h2 : T.map rightRanks ≤ L • P) :
    ∀ᵐ t ∂T, 0 < P (Ioo t.1 t.2.2 ×ˢ Ioo t.1 t.2.2) := by
  filter_upwards [ht,lift_null left_meas h1 (innerMass_ae ht h0 h2)] with t h hm
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn h.2.2.1
  obtain ⟨a,ha,hp⟩ := hm b hb
  have hs : Ioo (a:ℝ) b ⊆ Ioo t.1 t.2.2 := Ioo_subset_Ioo ha.le hb'.le
  exact hp.trans_le (measure_mono (prod_mono hs hs))

lemma triple_ne_zero (hgap : (∫ p, p.2 - p.1 ∂P) = 1)
    (h0 : P ≤ B • T.map outerRanks) : NeZero T := by
  constructor
  intro he
  rw [he,Measure.map_zero,smul_zero] at h0
  have hp := le_antisymm h0 (show (0 : Measure Pt) ≤ P from bot_le)
  simp [hp] at hgap

def ColumnRanks (P : Measure Pt) (x z y : ℝ) : Prop :=
  (0 < x ∧ x < z ∧ z < y ∧ y < 1) ∧
    Typical P x ∧ Typical P z ∧ Typical P y ∧
    0 < det2 (direction P x) (direction P y) ∧
    0 < det2 (direction P x) (direction P z) ∧
    0 < det2 (direction P z) (direction P y) ∧
    0 < P (Ioo x y ×ˢ Ioo x y)

theorem choose_columns [IsFiniteMeasure P] [NullSingletonClass (rho P)]
    (hr : Rectangles P) (ho : ∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1)
    (hgap : (∫ p, p.2 - p.1 ∂P) = 1) (ht : ∀ᵐ t ∂T, TripleOrder t)
    (hle : T.map outerRanks ≤ P) (h0 : P ≤ B • T.map outerRanks)
    (h1 : T.map leftRanks ≤ L • P) (h2 : T.map rightRanks ≤ L • P) :
    ∃ x z y, ColumnRanks P x z y := by
  have hn := triple_ne_zero hgap h0
  have hp := typical_pairs hr ho
  have hxy := ae_of_ae_map outer_meas.aemeasurable
    ((Measure.absolutelyContinuous_of_le hle).ae_le hp)
  have hxz := lift_null left_meas h1 hp
  have hzy := lift_null right_meas h2 hp
  obtain ⟨t,ho',hxy',hxz',hzy',hm⟩ :=
    (ht.and (hxy.and (hxz.and (hzy.and (inner_square_ae ht h0 h1 h2))))).exists
  exact ⟨t.1,t.2.1,t.2.2,ho',hxy'.1,hxz'.2.1,hxy'.2.1,hxy'.2.2,hxz'.2.2,hzy'.2.2,hm⟩

end
end BLBC.Sweep
