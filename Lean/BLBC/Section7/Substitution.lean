import BLBC.Section7.Double

/-!
# Jacobian in the second sweep

For two fixed abscissas compose the inverse moment map with
evaluation of a line at both abscissas. One linear substitution
then supplies the full density factor of equation (17).
-/
namespace BLBC.Sweep.Second
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def heights (x p : Pt) : Pt := (line p x.1,line p x.2)
def jac (ξ : Measure ℝ) (x : Pt) := ENNReal.ofReal ((x.2-x.1) / detA ξ)

def heightMap (ξ : Measure ℝ) (x : Pt) : Pt →ₗ[ℝ] Pt :=
  Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![(momentXX ξ - x.1 * meanX ξ) / detA ξ, (x.1-meanX ξ) / detA ξ;
       (momentXX ξ - x.2 * meanX ξ) / detA ξ, (x.2-meanX ξ) / detA ξ]

variable {ξ : Measure ℝ} {x p q : Pt}

lemma apply_heightMap (ξ : Measure ℝ) (x q : Pt) :
    heightMap ξ x q = heights x (inverse ξ q) := by
  rw [heightMap,Matrix.toLin_finTwoProd_apply]
  ext <;> simp only [heights,line,inverse] <;> ring

theorem det_heightMap (h : 0 < detA ξ) (x : Pt) :
    LinearMap.det (heightMap ξ x) = (x.2-x.1) / detA ξ := by
  rw [heightMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
  field_simp
  unfold detA
  ring

lemma height_join (h : x.1 < x.2) (p : Pt) :
    joinLine (x.1,line p x.1) (x.2,line p x.2) = p := by
  have he : (line p x.2 - line p x.1)/(x.2 - x.1) = p.2 := by
    rw [div_eq_iff (sub_ne_zero.mpr h.ne')]
    unfold line
    ring
  unfold joinLine
  dsimp only
  rw [he]
  ext <;> simp [line]

lemma jac_zero (hd : 0 < detA ξ) (h : ¬ x.1 < x.2) : jac ξ x = 0 :=
  ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (not_lt.mp h)) hd.le)

theorem substitute (hd : 0 < detA ξ) (h : x.1 < x.2) {G : Pt → ℝ≥0∞} (hg : Measurable G) :
    (∫⁻ z, G z ∂unitVolume.prod unitVolume) =
      ∫⁻ q, jac ξ x * square.indicator G (heights x (inverse ξ q)) := by
  let _ : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hp : 0 < (x.2-x.1) / detA ξ := div_pos (sub_pos.mpr h) hd
  have hp' : 0 < LinearMap.det (heightMap ξ x) := (det_heightMap hd x).symm ▸ hp
  have hm : Measurable (square.indicator G) := hg.indicator square_compact.measurableSet
  have hev : unitVolume.prod unitVolume = (volume : Measure Pt).restrict square := by
    rw [Measure.volume_eq_prod,unitVolume,Measure.prod_restrict]
    rfl
  rw [hev,← lintegral_indicator square_compact.measurableSet,lintegral_const_mul' _ _
    (show jac ξ x ≠ ∞ from ENNReal.ofReal_ne_top)]
  simp_rw [← apply_heightMap]
  rw [← lintegral_map hm (heightMap ξ x).continuous_of_finiteDimensional.measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hp'.ne',lintegral_smul_measure,
    det_heightMap hd,abs_of_pos (inv_pos.mpr hp),ENNReal.ofReal_inv_of_pos hp,
    smul_eq_mul,jac,← mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top,one_mul]

lemma linear_preimage (hd : 0 < detA ξ) (q : Pt) :
    q ∈ linear ξ '' domain ↔ inverse ξ q ∈ domain := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    rwa [inverse_left hd]
  · exact fun hp => ⟨_,hp,inverse_right hd q⟩

lemma heights_in (hx : x ∈ square) (hp : p ∈ domain) : heights x p ∈ square :=
  ⟨Ioo_subset_Icc_self (hp _ hx.1),Ioo_subset_Icc_self (hp _ hx.2)⟩

end
end BLBC.Sweep.Second
