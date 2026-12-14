import BLBC.Section8.Extrapolation

/-!
# Factorization of the determinant density

The scalar function is defined by evaluation in a fixed direction.
The orientation proof covers all typical abscissas including those
outside the three reference columns.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


def multiplier (P : Measure Pt) (x z y r : ℝ) :=
  dot (direction P r) (cutDirection (direction P x) (direction P z) (direction P y)
    (y-z) (z-x)) / (y-x)

def densityFactor (P : Measure Pt) (x z y : ℝ) :=
  (y-x) * det2 (direction P z) (direction P y) * det2 (direction P x) (direction P z) /
    ((y-z)*(z-x)*det2 (direction P x) (direction P y))

def baseLaw (P : Measure Pt) (x z y : ℝ) :=
  (rho P).withDensity (fun r => ENNReal.ofReal (multiplier P x z y r))

lemma multiplier_meas (P : Measure Pt) (x z y : ℝ) : Measurable (multiplier P x z y) := by
  have := direction_meas P
  unfold multiplier dot
  fun_prop

lemma multiplier_int (P : Measure Pt) (x z y : ℝ) :
    Integrable (multiplier P x z y) (rho P) := by
  let u := cutDirection (direction P x) (direction P z) (direction P y) (y-z) (z-x)
  have h := direction_integrable P
  exact ((h.fst.mul_const u.1).add (h.snd.mul_const u.2)).div_const _

instance baseLaw_finite (P : Measure Pt) (x z y : ℝ) :
    IsFiniteMeasure (baseLaw P x z y) := by
  apply isFiniteMeasure_withDensity
  have h := (hasFiniteIntegral_iff_norm _).mp (multiplier_int P x z y).hasFiniteIntegral
  simp only [Real.norm_eq_abs] at h
  exact (lt_of_le_of_lt (lintegral_mono (fun r => ENNReal.ofReal_le_ofReal
    (le_abs_self (multiplier P x z y r)))) h).ne

instance baseLaw_diffuse (P : Measure Pt) [NullSingletonClass (rho P)] (x z y : ℝ) :
    NullSingletonClass (baseLaw P x z y) :=
  ⟨fun _ => withDensity_absolutelyContinuous _ _ (measure_singleton _)⟩

variable {P : Measure Pt} {l : CutFamily} {x z y r s : ℝ}

lemma factor_pos (hc : ColumnRanks P x z y) : 0 < densityFactor P x z y := by
  obtain ⟨⟨_,h₁,h₂,_⟩,_,_,_,ha,hb,hc,_⟩ := hc
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr (h₁.trans h₂)) hc) hb)
    (mul_pos (mul_pos (sub_pos.mpr h₂) (sub_pos.mpr h₁)) ha)

lemma proportional (hc : ColumnRanks P x z y) (ho : comparesAt l P x z y) (hr : Typical P r) :
    0 ≤ multiplier P x z y r ∧
    coeffL (direction P z) (direction P y) (direction P r) =
      multiplier P x z y r * leftCoeff x z y r ∧
    coeffR (direction P x) (direction P z) (direction P r) =
      multiplier P x z y r * rightCoeff x z y r := by
  have hx := sub_pos.mpr hc.1.2.1
  have hy := sub_pos.mpr hc.1.2.2.1
  have he : leftCoeff x z y r * (y-z) + rightCoeff x z y r * (z-x) = y-x := by
    rw [leftCoeff,rightCoeff,div_mul_cancel₀ _ hy.ne',div_mul_cancel₀ _ hx.ne']
    ring
  rw [multiplier,dot_cut]
  exact oriented_forms (sign_test hc ho hr) (sub_pos.mpr (hc.1.2.1.trans hc.1.2.2.1)) he

theorem factorization (hc : ColumnRanks P x z y) (ho : comparesAt l P x z y)
    (hr : Typical P r) (hs : Typical P s) :
    detField P (r,s) = (s-r) * densityFactor P x z y *
      (multiplier P x z y r * multiplier P x z y s) := by
  obtain ⟨_,hr₁,hr₂⟩ := proportional hc ho hr
  obtain ⟨_,hs₁,hs₂⟩ := proportional hc ho hs
  have h := coeff_det (direction P x) (direction P z) (direction P y)
    (direction P r) (direction P s)
  rw [hr₁,hr₂,hs₁,hs₂] at h
  obtain ⟨⟨_,hx,hy,_⟩,_,_,_,ha,hb,hc,_⟩ := hc
  have h₁ := sub_pos.mpr hx
  have h₂ := sub_pos.mpr hy
  rw [detField,densityFactor]
  dsimp only
  unfold leftCoeff rightCoeff at h
  field_simp at h ⊢
  linear_combination -h

end
end BLBC.Sweep.Local

