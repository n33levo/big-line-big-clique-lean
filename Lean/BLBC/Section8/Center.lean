import BLBC.Section7.Main

/-!
# Uniform centers and the change of scale for Section 8
-/
namespace BLBC.Sweep.Local
open MeasureTheory Set Metric Filter Topology Second
open scoped ENNReal
noncomputable section

def centers (Q : Set Pt) : Measure Pt := (volume Q)⁻¹ • volume.restrict Q
def zoom (n : ℕ) (p q : Pt) : Pt := (n:ℝ) • (p-q)
def unzoom (n : ℕ) (p z : Pt) : Pt := p - (n:ℝ)⁻¹ • z
def atOffset (n : ℕ) (q z : Pt) : Pt := q + (n:ℝ)⁻¹ • z

variable {Q E : Set Pt} {n : ℕ}

lemma centers_prob (hc : IsCompact Q) (hv : 0 < volume Q) : IsProbabilityMeasure (centers Q) := by
  constructor
  rw [centers,smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel hv.ne' hc.measure_lt_top.ne]

lemma centers_mem (hc : IsCompact Q) : ∀ᵐ q ∂centers Q, q ∈ Q :=
  (ae_restrict_mem hc.measurableSet).filter_mono (Measure.ae_smul_measure_le _)

lemma zoom_cont (n : ℕ) (p : Pt) : Continuous (zoom n p) := by unfold zoom; fun_prop

lemma unzoom_cont (n : ℕ) (p : Pt) : Continuous (unzoom n p) := by unfold unzoom; fun_prop

lemma unzoom_zoom (hn : 0 < n) (p q : Pt) : unzoom n p (zoom n p q) = q := by
  rw [unzoom,zoom,inv_smul_smul₀ (by positivity : (n:ℝ) ≠ 0),sub_sub_cancel]

lemma zoom_unzoom (hn : 0 < n) (p z : Pt) : zoom n p (unzoom n p z) = z := by
  rw [zoom,unzoom,sub_sub_cancel,smul_inv_smul₀ (by positivity : (n:ℝ) ≠ 0)]

lemma zoom_offset (hn : 0 < n) (q z : Pt) : zoom n (atOffset n q z) q = z := by
  rw [zoom,atOffset,add_sub_cancel_left,smul_inv_smul₀ (by positivity : (n:ℝ) ≠ 0)]

lemma offset_zoom (hn : 0 < n) (p q : Pt) : atOffset n q (zoom n p q) = p := by
  rw [atOffset,zoom,inv_smul_smul₀ (by positivity : (n:ℝ) ≠ 0),add_sub_cancel]

lemma zoom_volume (hn : 0 < n) (p : Pt) (E : Set Pt) :
    volume (zoom n p ⁻¹' E) = ((n:ℝ≥0∞)^2)⁻¹ * volume E := by
  let _ : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have he : zoom n p = (fun z : Pt => (-(n:ℝ)) • z) ∘ fun q => -p + q := by
    funext q
    rw [Function.comp_apply,neg_smul,← smul_neg,neg_add_rev,neg_neg,add_comm,← sub_eq_add_neg]
    rfl
  have hr : Module.finrank ℝ Pt = 2 := by simp [Pt,Module.finrank_prod]
  rw [he,Set.preimage_comp,measure_preimage_add,
    Measure.addHaar_preimage_smul _ (neg_ne_zero.mpr (by positivity) : -(n:ℝ) ≠ 0),hr,neg_sq,
    abs_of_pos (by positivity),ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]

theorem zoom_law (hn : 0 < n) (p : Pt) (Q : Set Pt) :
    (centers Q).map (zoom n p) =
      (volume Q)⁻¹ • ((n:ℝ≥0∞)^2)⁻¹ • volume.restrict (unzoom n p ⁻¹' Q) := by
  ext E hE
  rw [Measure.map_apply (zoom_cont _ _).measurable hE,centers,smul_apply,
    Measure.restrict_apply (hE.preimage (zoom_cont _ _).measurable),
    smul_apply,smul_apply,Measure.restrict_apply hE,smul_eq_mul,smul_eq_mul]
  have h : zoom n p ⁻¹' E ∩ Q = zoom n p ⁻¹' (E ∩ unzoom n p ⁻¹' Q) := by
    ext q
    simp only [mem_inter_iff,mem_preimage,unzoom_zoom hn]
  rw [h,zoom_volume hn,smul_eq_mul]

theorem zoom_bound (hn : 0 < n) (p : Pt) (Q E : Set Pt) :
    centers Q (zoom n p ⁻¹' E) ≤ (volume Q)⁻¹ * (((n:ℝ≥0∞)^2)⁻¹ * volume E) := by
  rw [centers,smul_apply,smul_eq_mul,← zoom_volume hn p E]
  exact mul_le_mul_right (Measure.restrict_le_self _) _

end
end BLBC.Sweep.Local
