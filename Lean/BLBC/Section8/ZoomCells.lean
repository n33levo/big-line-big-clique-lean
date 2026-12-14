import BLBC.Section8.LocalOrder

/-!
# Physical tiles at scale R in the recentered coordinates
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


def back (n R : ℕ) (q z : Pt) := atOffset n q ((R:ℝ) • z)
def patchAt (P : Finset Pt) (R : ℕ) (q : Pt) (p : Index) :=
  back P.card R q ⁻¹' Second.cell P p.1 p.2
def tagAt (P : Finset Pt) (R : ℕ) (q : Pt) (p : Index) := (R:ℝ)⁻¹ • site P q p

lemma back_cont (n R : ℕ) (q : Pt) : Continuous (back n R q) := by
  unfold back atOffset
  fun_prop

variable {P : Finset Pt} {p : Index} {L n R : ℕ} {z q : Pt}

lemma back_volume (hn : 0 < n) (hR : 0 < R) (q : Pt) (S : Set Pt) :
    volume (back n R q ⁻¹' S) = ((n:ℝ≥0∞)/(R:ℝ≥0∞))^2 * volume S := by
  let _ : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have he : back n R q = (fun x : Pt => q+x) ∘ (fun x => ((n:ℝ)⁻¹ * R) • x) := by
    ext x <;> simp [back,atOffset,mul_smul]
  have hd : Module.finrank ℝ Pt = 2 := by simp [Pt,Module.finrank_prod]
  have hn' : (0:ℝ) < n := by positivity
  have hR' : (0:ℝ) < R := by positivity
  rw [he,Set.preimage_comp,Measure.addHaar_preimage_smul _ (by positivity),
    measure_preimage_add,hd,abs_of_pos (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos hn',
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,ENNReal.inv_pow,
    ENNReal.mul_inv (by right; finiteness) (by right; positivity),inv_inv,div_eq_mul_inv]

lemma back_ae (hn : 0 < n) (hR : 0 < R) (q : Pt) {F : Pt → Prop}
    (h : ∀ᵐ x ∂volume, F x) : ∀ᵐ z ∂volume, F (back n R q z) := by
  rw [ae_iff] at *
  change volume (back n R q ⁻¹' {x | ¬ F x}) = 0
  rw [back_volume hn hR,h,mul_zero]

lemma patchAt_meas (hp : p ∈ pairs P) (q : Pt) (R : ℕ) :
    MeasurableSet (patchAt P R q p) :=
  (Second.cell_compact hp).measurableSet.preimage (back_cont _ _ _).measurable

lemma patchAt_finite (hp : p ∈ pairs P) (hR : 0 < R) (q : Pt) :
    volume (patchAt P R q p) < ∞ := by
  have hn : 0 < P.card := card_pos.mpr ⟨_,(mem_pairs.mp hp).1⟩
  rw [patchAt,back_volume hn hR]
  exact ENNReal.mul_lt_top (by finiteness) (Second.cell_compact hp).measure_lt_top

lemma patchAt_area (hx : InjOn Prod.fst (P : Set Pt)) (hp : p ∈ pairs P)
    (hR : 0 < R) (q : Pt) :
    volume.real (patchAt P R q p) = spread p / (R:ℝ)^2 := by
  have hn : 0 < P.card := card_pos.mpr ⟨_,(mem_pairs.mp hp).1⟩
  rw [Measure.real_def,patchAt,back_volume hn hR,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,← Measure.real_def,
    Second.cell_area hx hp,spread]
  field_simp

lemma tagAt_dist (hs : ∀ x ∈ P, x ∈ square) (hl : LineBound P L) (hn : 0 < P.card)
    (hR : 0 < R) (hz : z ∈ patchAt P R q p) :
    dist z (tagAt P R q p) ≤ L / (R:ℝ) := by
  have h := Second.cell_distance hs hl (show back P.card R q z ∈ Second.cell P p.1 p.2 from hz)
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card)
  rw [mul_div_cancel₀ _ (by positivity : (P.card:ℝ) ≠ 0)] at h'
  have he : dist (zoom P.card (back P.card R q z) q) (site P q p) ≤ (L:ℝ) := by
    rw [site,zoom,zoom,dist_smul₀,Real.norm_natCast,dist_sub_right]
    exact h'
  rw [back,zoom_offset hn] at he
  rw [tagAt,← inv_smul_smul₀ (by positivity : (R:ℝ) ≠ 0) z,dist_smul₀,norm_inv,
    Real.norm_natCast,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end
end BLBC.Sweep.Local

