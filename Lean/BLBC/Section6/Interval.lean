import BLBC.Section6.Basis

/-!
# A diffuse horizontal coordinate on an interval of ranks
-/
namespace BLBC.Sweep
open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section

def horizontal (P : Measure Pt) (x z y r : ℝ) :=
  ratio (direction P x) (direction P z) (direction P y) (direction P r)

def gain (P : Measure Pt) (x z y r : ℝ) :=
  weight (direction P x) (direction P z) (direction P y) (direction P r)

def diagonalLaw (P : Measure Pt) (x z y : ℝ) :=
  ((rho P).restrict (Ioo x y)).withDensity (fun r => ENNReal.ofReal (gain P x z y r))

lemma horizontal_meas (P : Measure Pt) (x z y : ℝ) : Measurable (horizontal P x z y) :=
  (ratio_meas _ _ _).comp (direction_meas P)

lemma gain_meas (P : Measure Pt) (x z y : ℝ) : Measurable (gain P x z y) :=
  (weight_cont _ _ _).measurable.comp (direction_meas P)

lemma gain_integrable (P : Measure Pt) (x z y : ℝ) : Integrable (gain P x z y) (rho P) := by
  let v := cutDirection (direction P x) (direction P z) (direction P y) 1 1
  have h := direction_integrable P
  have he : gain P x z y = fun r => dot (direction P r) v := funext fun _ => (dot_diagonal _ _ _ _).symm
  rw [he]
  exact (h.fst.mul_const v.1).add (h.snd.mul_const v.2)

variable {P : Measure Pt} {x z y : ℝ}

lemma ColumnRanks.cone (hc : ColumnRanks P x z y) :
    ∀ᵐ r ∂rho P, r ∈ Ioo x y → 0 < gain P x z y r ∧ horizontal P x z y r ∈ Icc (0:ℝ) 1 := by
  obtain ⟨_,hx,_,hy,hu,h₁,h₂,_⟩ := hc
  filter_upwards [hx.2.2,hy.2.2,direction_ne_zero P] with r hl hr hn h
  have hw := weight_pos hu h₁ h₂ hn (hl.1 h.1) (hr.2 h.2)
  exact ⟨hw,ratio_mem h₁ h₂ hw (hl.1 h.1) (hr.2 h.2)⟩

lemma ColumnRanks.gain_pos (hc : ColumnRanks P x z y) :
    ∀ᵐ r ∂(rho P).restrict (Ioo x y), 0 < gain P x z y r :=
  (ae_restrict_iff' measurableSet_Ioo).mpr (hc.cone.mono fun _ h hr => (h hr).1)

lemma ColumnRanks.diagonal_ac (hc : ColumnRanks P x z y) :
    (rho P).restrict (Ioo x y) ≪ diagonalLaw P x z y :=
  withDensity_absolutelyContinuous' (gain_meas _ _ _ _).ennreal_ofReal.aemeasurable
    (hc.gain_pos.mono fun _ h => (ENNReal.ofReal_pos.mpr h).ne')

lemma diagonal_dom (P : Measure Pt) (x z y : ℝ) :
    diagonalLaw P x z y ≪ (rho P).restrict (Ioo x y) :=
  withDensity_absolutelyContinuous _ _

lemma ColumnRanks.finite_diagonal (hc : ColumnRanks P x z y) :
    IsFiniteMeasure (diagonalLaw P x z y) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (gain_integrable P x z y).integrableOn
    (hc.gain_pos.mono fun _ h => h.le)]
  exact ENNReal.ofReal_ne_top

variable [IsFiniteMeasure P]

lemma ColumnRanks.diagonal_ne (hc : ColumnRanks P x z y) (hr : Rectangles P)
    (ho : ∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1) :
    diagonalLaw P x z y ≠ 0 := by
  intro he
  have hnull := hc.diagonal_ac (s := univ) (by rw [he]; rfl)
  rw [Measure.restrict_apply_univ] at hnull
  have hp := hc.2.2.2.2.2.2.2
  apply hp.ne'
  apply pair_ac hr ho
  rw [Measure.prod_prod,hnull,zero_mul]

lemma ColumnRanks.pair_order (hc : ColumnRanks P x z y) (hr : Rectangles P)
    (ho : ∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1) :
    ∀ᵐ p ∂P.restrict (window x y), 0 ≤ horizontal P x z y p.1 ∧
      horizontal P x z y p.1 < horizontal P x z y p.2 ∧ horizontal P x z y p.2 ≤ 1 := by
  have hac := (pair_ac hr ho).ae_le
  have h₁ : ∀ᵐ p ∂P, p.1 ∈ Ioo x y → 0 < gain P x z y p.1 ∧
      horizontal P x z y p.1 ∈ Icc (0:ℝ) 1 := hac (Measure.quasiMeasurePreserving_fst.ae hc.cone)
  have h₂ : ∀ᵐ p ∂P, p.2 ∈ Ioo x y → 0 < gain P x z y p.2 ∧
      horizontal P x z y p.2 ∈ Icc (0:ℝ) 1 := hac (Measure.quasiMeasurePreserving_snd.ae hc.cone)
  obtain ⟨_,_,_,_,hu,ha,hb,_⟩ := hc
  apply (ae_restrict_iff' (window_meas x y)).mpr
  filter_upwards [h₁,h₂,detField_pos hr ho] with p hl hr' hd hp
  exact ⟨(hl hp.1).2.1,ratio_lt hu ha hb (hl hp.1).1 (hr' hp.2).1 hd,(hr' hp.2).2.2⟩

theorem ColumnRanks.diffuse (hc : ColumnRanks P x z y) (hr : Rectangles P)
    (ho : ∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1)
    {T : Measure Triple} [IsFiniteMeasure T] {B L : ℝ≥0} (ht : ∀ᵐ t ∂T, TripleOrder t)
    (h0 : P ≤ B • T.map outerRanks) (h1 : T.map leftRanks ≤ L • P)
    (h2 : T.map rightRanks ≤ L • P) :
    NullSingletonClass (((rho P).restrict (Ioo x y)).map (horizontal P x z y)) ∧
    NullSingletonClass ((diagonalLaw P x z y).map (horizontal P x z y)) := by
  let f := fun r => (horizontal P x z y r + 1)/3
  have hf : Measurable f := ((horizontal_meas P x z y).add_const 1).div_const 3
  have hf' : ∀ᵐ p ∂P.restrict (window x y), 0 < f p.1 ∧ f p.1 < f p.2 ∧ f p.2 < 1 := by
    filter_upwards [hc.pair_order hr ho] with p hp
    unfold f
    rcases hp with ⟨h,h',h''⟩
    constructor
    · linarith
    · constructor <;> linarith
  obtain ⟨hfst,hsnd⟩ := push_diffuse hr.planar ht h0 h1 h2 hf hf'
  have h := diffuse_of_endpoints hr (ho.mono fun _ h => h.2.1) hc.2.2.2.2.2.2.2 hf hfst hsnd
  have hρ : NullSingletonClass (((rho P).restrict (Ioo x y)).map (horizontal P x z y)) := by
    constructor
    intro a
    have ha := h.measure_singleton ((a+1)/3)
    rw [Measure.map_apply hf (measurableSet_singleton _)] at ha
    rw [Measure.map_apply (horizontal_meas _ _ _ _) (measurableSet_singleton _)]
    apply measure_mono_null _ ha
    exact fun r hr => congrArg (fun t : ℝ => (t+1)/3) (show horizontal P x z y r = a from hr)
  exact ⟨hρ,⟨fun a => (diagonal_dom P x z y).map (horizontal_meas _ _ _ _) (hρ.measure_singleton a)⟩⟩

end
end BLBC.Sweep
