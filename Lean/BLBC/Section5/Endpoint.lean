import BLBC.Section5.Plucker
import BLBC.Section5.Projections
import Mathlib.MeasureTheory.Measure.Support

/-!
# If an endpoint had an atom

Disintegrate only at the singleton in question. The intervening rank
forces the right endpoint strictly above the bottom of its support.
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

def partnerLaw (P : Measure Pt) (a : ℝ) := (P.restrict ({a} ×ˢ univ)).snd

instance (P : Measure Pt) [IsFiniteMeasure P] (a : ℝ) : IsFiniteMeasure (partnerLaw P a) := by
  unfold partnerLaw; infer_instance

lemma partnerLaw_apply (P : Measure Pt) (a : ℝ) {S : Set ℝ} (hs : MeasurableSet S) :
    partnerLaw P a S = P ({a} ×ˢ S) := by
  rw [partnerLaw,Measure.snd_apply hs,Measure.restrict_apply (measurable_snd hs)]
  apply congrArg P
  ext p
  simp [and_comm]

lemma partnerLaw_ae {P : Measure Pt} {a : ℝ} {b : ℝ → Prop} (hb : MeasurableSet {x | b x}) :
    (∀ᵐ y ∂partnerLaw P a, b y) ↔ ∀ᵐ p ∂P, p.1 = a → b p.2 := by
  unfold partnerLaw Measure.snd
  rw [ae_map_iff measurable_snd.aemeasurable hb,
    ae_restrict_iff' ((measurableSet_singleton a).prod MeasurableSet.univ)]
  simp

lemma lift_null {X : Type} [MeasurableSpace X] {P : Measure Pt} {T : Measure X}
    {f : X → Pt} {c : ℝ≥0} (hf : Measurable f) (h : T.map f ≤ c • P)
    {b : Pt → Prop} (hb : ∀ᵐ p ∂P, b p) : ∀ᵐ t ∂T, b (f t) :=
  ae_of_ae_map hf.aemeasurable ((Measure.absolutelyContinuous_of_le_smul h).ae_le hb)

variable {P : Measure Pt} [IsFiniteMeasure P] {T : Measure Triple} [IsFiniteMeasure T]
    {B L : ℝ≥0} {a s : ℝ}

omit [IsFiniteMeasure P] [IsFiniteMeasure T] in
lemma strict_edge (ht : ∀ᵐ t ∂T, TripleOrder t) (h0 : P ≤ B • T.map outerRanks)
    (h1 : T.map leftRanks ≤ L • P) (hs : ∀ᵐ p ∂P, p.1 = a → s ≤ p.2) :
    ∀ᵐ p ∂P, p.1 = a → s < p.2 := by
  apply (Measure.absolutelyContinuous_of_le_smul h0).ae_le
  apply (ae_map_iff outer_meas.aemeasurable (by
    change MeasurableSet {p : Pt | p.1 = a → s < p.2}
    simp only [imp_iff_or_not,Set.ofPred_or]
    exact (measurableSet_lt measurable_const measurable_snd).union
      (measurableSet_eq_fun measurable_fst measurable_const).compl)).mpr
  filter_upwards [ht,lift_null left_meas h1 hs] with t ht' hha ha
  exact lt_of_le_of_lt (hha ha) ht'.2.2.1

omit [IsFiniteMeasure P] [IsFiniteMeasure T] in
lemma bottom_partner (ho : ∀ᵐ p ∂P, p.1 < p.2)
    (ha : P.fst {a} ≠ 0) :
    ∃ s, a ≤ s ∧ s ∈ (partnerLaw P a).support ∧ (∀ᵐ p ∂P, p.1 = a → s ≤ p.2) := by
  let ν := partnerLaw P a
  have hn : NeZero ν := by
    constructor
    intro hz
    apply ha
    rw [Measure.fst_apply (measurableSet_singleton a),
      show Prod.fst ⁻¹' ({a} : Set ℝ) = ({a} ×ˢ (univ : Set ℝ)) by ext; simp,
      ← partnerLaw_apply P a MeasurableSet.univ]
    exact congrArg (fun m : Measure ℝ => m univ) hz
  have hb : ν.support ⊆ Ici a := by
    apply Measure.support_subset_of_isClosed isClosed_Ici
    apply (partnerLaw_ae (b := fun y => y ∈ Ici a) measurableSet_Ici).mpr
    filter_upwards [ho] with p hp e
    exact e ▸ hp.le
  have hν : ∀ᵐ x ∂ν, x ∈ ν.support := Measure.support_mem_ae
  obtain ⟨x,hx⟩ := hν.exists
  have hne : ν.support.Nonempty := ⟨x,hx⟩
  have hbd : BddBelow ν.support := ⟨a,fun _ h => hb h⟩
  have hs := Measure.isClosed_support.csInf_mem hne hbd
  refine ⟨sInf ν.support,hb hs,hs,?_⟩
  apply (partnerLaw_ae (b := fun y => y ∈ Ici (sInf ν.support)) measurableSet_Ici).mp
  exact hν.mono fun _ h => csInf_le hbd h

omit [IsFiniteMeasure T] in
lemma partner_windows (hs : s ∈ (partnerLaw P a).support) (he : ∀ᵐ p ∂P, p.1 = a → s < p.2) :
    (∃ w, s < w ∧ 0 < P.real ({a} ×ˢ Ioi w)) ∧
    ∀ r, s < r → 0 < P.real ({a} ×ˢ Ioo s r) := by
  let ν := partnerLaw P a
  have hν : ∀ᵐ y ∂ν, s < y :=
    (partnerLaw_ae (b := fun y => s < y) measurableSet_Ioi).mpr he
  have hpos (y : ℝ) (hy : y ∈ ν.support) (U : Set ℝ) (hu : U ∈ 𝓝 y) :
      0 < ν U := (Measure.mem_support_iff_forall y).mp hy U hu
  constructor
  · have hn : NeZero ν := ⟨fun h => (hpos s hs univ univ_mem).ne'
        (congrArg (fun m : Measure ℝ => m univ) h)⟩
    have hsup : ∀ᵐ y ∂ν, y ∈ ν.support := Measure.support_mem_ae
    obtain ⟨y,hy,hsy⟩ := (hsup.and hν).exists
    obtain ⟨w,hsw,hwy⟩ := exists_between hsy
    refine ⟨w,hsw,ENNReal.toReal_pos ?_ (measure_ne_top _ _)⟩
    rw [← partnerLaw_apply P a measurableSet_Ioi]
    exact (hpos y hy _ (Ioi_mem_nhds hwy)).ne'
  · intro r hr
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    rw [← partnerLaw_apply P a measurableSet_Ioo]
    apply ne_of_gt
    apply (hpos s hs _ (Iio_mem_nhds hr)).trans_le
    apply measure_mono_ae
    filter_upwards [hν] with y hy h
    exact ⟨hy,h⟩

end
end BLBC.Sweep
