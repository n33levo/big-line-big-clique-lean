import Paper.Extra.Bisector
import Manuscript.Resampling

/-! Page 13. Push the actual marginal inequalities through the slope in
the orthonormal frame. An increasing affine rescaling places the slopes
in (0,1) for the existing atom theorem. -/
namespace BLBC.Sweep.Paper.Cone
open MeasureTheory Set Manuscript.Atoms
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1200000

variable {P : Measure Pt} [IsFiniteMeasure P] {T : Measure Triple} [IsFiniteMeasure T]
  {B L : ℝ≥0} {x y : ℝ}

def g (P : Measure Pt) (r : ℝ) := unit (direction P r)
def h (P : Measure Pt) (b : Pt) (r : ℝ) := slope b (g P r)
def weighted (ρ : Measure ℝ) (P : Measure Pt) (b : Pt) :=
  ρ.withDensity (fun r => ENNReal.ofReal (dot b (g P r)))

lemma slope_meas (b : Pt) : Measurable (slope b) := by unfold slope dot; fun_prop
lemma g_meas (P : Measure Pt) : Measurable (g P) := unit_meas.comp (direction_meas P)
lemma h_meas (P : Measure Pt) (b : Pt) : Measurable (h P b) :=
  (slope_meas b).comp (g_meas P)

lemma det_nn {d e : Pt} (hd : d ≠ 0) (he : e ≠ 0) (h : 0 ≤ det2 d e) :
    0 ≤ det2 (unit d) (unit e) := by
  rw [det_unit hd he]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (length_nn _))
    (inv_nonneg.mpr (length_nn _))) h

omit [IsFiniteMeasure P] in
theorem frame (hx : Typical P x) (hy : Typical P y)
    (hd : 0 < det2 (direction P x) (direction P y)) :
    ∃ (b : Pt) (c : ℝ), dot b b = 1 ∧ det2 b (turn b) = 1 ∧
      dot b (g P x) = c ∧ dot b (g P y) = c ∧ 0 < c ∧
      ∀ᵐ r ∂rho P, r ∈ Ioo x y → c ≤ dot b (g P r) ∧ |h P b r| ≤ 1/c := by
  obtain ⟨b,hb,_,ht,he,hc,hw⟩ := bisector (unit_dot _) (unit_dot _) (det_pos hd)
  refine ⟨b,_,hb,ht,rfl,he.symm,hc,?_⟩
  filter_upwards [hx.2.2,hy.2.2,direction_ne_zero P] with r hl hr hne h'
  exact hw _ (unit_dot _) (det_nn hx.2.1 hne (hl.1 h'.1)) (det_nn hne hy.2.1 (hr.2 h'.2))

lemma strict {b d e : Pt} (hb : dot b b = 1) (hd : 0 < dot b d) (he : 0 < dot b e)
    (hp : 0 < det2 d e) : slope b d < slope b e := by
  rw [determinant hb hd he] at hp
  exact sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_left hp he.le) hd.le)

theorem exclude (hr : Rectangles P) (ho : ∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1)
    (hp : 0 < P (window x y)) (ht : ∀ᵐ t ∂T, TripleOrder t)
    (h0 : P ≤ B • T.map outerRanks) (h1 : T.map leftRanks ≤ L • P)
    (h2 : T.map rightRanks ≤ L • P) {b : Pt} {c : ℝ} (hb : dot b b = 1) (hc : 0 < c)
    (ha : ∀ᵐ r ∂rho P, r ∈ Ioo x y → c ≤ dot b (g P r) ∧ |h P b r| ≤ 1/c) :
    let ρ := (rho P).restrict (Ioo x y)
    let μ := weighted ρ P b
    ρ ≪ μ ∧ μ ≪ ρ ∧ NullSingletonClass (μ.map (h P b)) ∧
      NullSingletonClass (ρ.map (h P b)) ∧ NullSingletonClass (ρ.map (g P)) := by
  let f := fun r => (c * h P b r + 2)/4
  have hm := h_meas P b
  have hf : Measurable f := by unfold f; fun_prop
  have in01 (r : ℝ) (h' : |h P b r| ≤ 1/c) : 0 < f r ∧ f r < 1 := by
    have h₁ := (le_div_iff₀ hc).mp h'
    unfold f
    constructor <;> nlinarith [le_abs_self (h P b r),neg_le_abs (h P b r)]
  have hf' : ∀ᵐ p ∂P.restrict (window x y), 0 < f p.1 ∧ f p.1 < f p.2 ∧ f p.2 < 1 := by
    have hac := (pair_ac hr ho).ae_le
    have hl := hac (Measure.quasiMeasurePreserving_fst.ae ha)
    have hu := hac (Measure.quasiMeasurePreserving_snd.ae ha)
    apply (ae_restrict_iff' (window_meas x y)).mpr
    filter_upwards [hl,hu,detField_pos hr ho] with p hl' hu' hdet h'
    obtain ⟨hd,h₁⟩ := hl' h'.1
    obtain ⟨he,h₂⟩ := hu' h'.2
    have hlt : h P b p.1 < h P b p.2 := strict hb (hc.trans_le hd) (hc.trans_le he) (det_pos hdet)
    refine ⟨(in01 _ h₁).1,?_,(in01 _ h₂).2⟩
    unfold f
    gcongr
  obtain ⟨hl,hu⟩ := push_diffuse hr.planar ht h0 h1 h2 hf hf'
  have hσ := diffuse_of_endpoints hr (ho.mono fun _ h => h.2.1) hp hf hl hu
  let ρ := (rho P).restrict (Ioo x y)
  have hh : NullSingletonClass (ρ.map (h P b)) := by
    constructor
    intro z
    have hz := hσ.measure_singleton ((c*z+2)/4)
    rw [Measure.map_apply hf (measurableSet_singleton _)] at hz
    rw [Measure.map_apply hm (measurableSet_singleton _)]
    exact measure_mono_null (fun r hr => congrArg (fun t : ℝ => (c*t+2)/4)
      (show h P b r = z from hr)) hz
  have ac : weighted ρ P b ≪ ρ := withDensity_absolutelyContinuous _ _
  have he : ρ ≪ weighted ρ P b := by
    have hg := g_meas P
    have hd : Measurable (fun r => dot b (g P r)) := by unfold dot; fun_prop
    apply withDensity_absolutelyContinuous' hd.ennreal_ofReal.aemeasurable
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr ha] with r h'
    exact (ENNReal.ofReal_pos.mpr (hc.trans_le h'.1)).ne'
  refine ⟨he,ac,⟨fun z => ac.map hm (hh.measure_singleton z)⟩,hh,?_⟩
  constructor
  intro z
  have hz := hh.measure_singleton (slope b z)
  rw [Measure.map_apply hm (measurableSet_singleton _)] at hz
  rw [Measure.map_apply (g_meas P) (measurableSet_singleton _)]
  exact measure_mono_null (fun r hr => congrArg (slope b) (show g P r = z from hr)) hz

lemma det_nonzero {b u v : Pt} (hb : dot b b = 1) (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : 0 < dot b (unit u)) (hc : 0 < dot b (unit v))
    (hne : slope b (unit v) ≠ slope b (unit u)) : det2 u v ≠ 0 := by
  have hd := determinant hb ha hc
  rw [det_unit hu hv] at hd
  intro hzero
  rw [hzero,mul_zero] at hd
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) ha.ne') hc.ne') hd.symm

/-- Lemma 7.1 in the order of pp. 12–13. Only the extreme directions
are fixed before proving that the slope law is diffuse. -/
theorem choose_columns [NullSingletonClass (rho P)] (hr : Rectangles P)
    (ho : ∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1)
    (hgap : (∫ p, p.2 - p.1 ∂P) = 1) (ht : ∀ᵐ t ∂T, TripleOrder t)
    (hle : T.map outerRanks ≤ P) (h0 : P ≤ B • T.map outerRanks)
    (h1 : T.map leftRanks ≤ L • P) (h2 : T.map rightRanks ≤ L • P) :
    ∃ x z y, ColumnRanks P x z y := by
  have hn := triple_ne_zero hgap h0
  have hxy := ae_of_ae_map outer_meas.aemeasurable
    ((Measure.absolutelyContinuous_of_le hle).ae_le (typical_pairs hr ho))
  obtain ⟨t,ht',⟨hx,hy,hd⟩,hp⟩ :=
    (ht.and (hxy.and (Manuscript.inner_square_ae ht h0 h1 h2))).exists
  let x := t.1
  let y := t.2.2
  obtain ⟨b,c,hb,_,hl,hu,hc,ha⟩ := frame hx hy hd
  have hs := (exclude hr ho hp ht h0 h1 h2 hb hc ha).2.2.2.1
  have away (s : ℝ) : ∀ᵐ z ∂rho P, z ∈ Ioo x y → h P b z ≠ h P b s := by
    apply (ae_restrict_iff' measurableSet_Ioo).mp
    have hz := hs.measure_singleton (h P b s)
    rw [Measure.map_apply (h_meas _ _) (measurableSet_singleton _)] at hz
    exact measure_eq_zero_iff_ae_notMem.mp hz
  have hg : ∀ᵐ z ∂rho P, z ∈ Ioo x y → ColumnRanks P x z y := by
    filter_upwards [away x,away y,ha,hx.2.2,hy.2.2,typical_ae hr ho] with z h₁ h₂ h₃ h₄ h₅ hz h'
    have hpz := hc.trans_le (h₃ h').1
    have hpx := hl.trans_gt hc
    have hpy := hu.trans_gt hc
    exact ⟨⟨ht'.1,h'.1,h'.2,ht'.2.2.2⟩,hx,hz,hy,hd,
      lt_of_le_of_ne (h₄.1 h'.1)
        (det_nonzero hb hx.2.1 hz.2.1 hpx hpz (h₁ h')).symm,
      lt_of_le_of_ne (h₅.2 h'.2)
        (det_nonzero hb hz.2.1 hy.2.1 hpz hpy (Ne.symm (h₂ h'))).symm,hp⟩
  have hfirst := (pair_ac hr ho).ae_le (Measure.quasiMeasurePreserving_fst.ae hg)
  obtain ⟨p,hp',hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
    (ae_restrict_of_ae hfirst)
  exact ⟨x,p.1,y,hgood hp'.1⟩

end
end BLBC.Sweep.Paper.Cone
