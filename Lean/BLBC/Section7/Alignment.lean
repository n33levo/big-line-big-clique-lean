import BLBC.Section7.Strips
import BLBC.Section7.Sequence

/-!
# The motion equation brings the blocker close in height to its partner
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set
noncomputable section

def unitV (v : Pt) := ‖v‖⁻¹ • v

lemma unitV_norm {v : Pt} (h : 0 < ‖v‖) : ‖unitV v‖ = 1 := by
  rw [unitV,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

lemma square_diff {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |x-y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

lemma square_det {i j v : Pt} (hi : i ∈ square) (hj : j ∈ square) (hv : ‖v‖ ≤ 1) :
    |det2 (j-i) v| ≤ 2 := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hv
  simp only [det2,Prod.fst_sub,Prod.snd_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (square_diff hj.1 hi.1)).trans hv.2)
    ((mul_le_of_le_one_left (abs_nonneg _) (square_diff hj.2 hi.2)).trans hv.1)).trans (by norm_num)

variable {P : Finset Pt} {w : Pt → Pt} {i j s : Pt} {δ γ t : ℝ}

lemma normal_bound (hw : IsMotion P w) (hi : i ∈ P) (hj : j ∈ P) (hs : s ∈ P)
    (hi' : i ∈ square) (hj' : j ∈ square) (h₀ : 0 < t) (h₁ : t < 1)
    (he : s = (1-t) • i + t • j) (hv : ‖w j‖ ≤ 1) (hu : ‖w s‖ ≤ 1) :
    (1-t) * |det2 (j-i) (w i)| ≤ 4 := by
  have hm := hw i hi j hj s hs t h₀ h₁ he
  rw [det2_sub_right,det2_sub_right,det2_smul_right,det2_smul_right] at hm
  have he' : (1-t) * det2 (j-i) (w i) = det2 (j-i) (w s) - t * det2 (j-i) (w j) := by
    linarith only [hm]
  rw [← abs_of_pos (sub_pos.mpr h₁),← abs_mul,he']
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos h₀]
  exact (add_le_add (square_det hi' hj' hu) ((mul_le_of_le_one_left (abs_nonneg _) h₁.le).trans
    (square_det hi' hj' hv))).trans (by norm_num)

theorem blocker_height (hw : IsMotion P w) (hi : i ∈ P) (hj : j ∈ P) (hs : s ∈ P)
    (hi' : i ∈ square) (hj' : j ∈ square) (he : s ∈ openSegment ℝ i j)
    (hv : ‖w j‖ ≤ 1) (hu : ‖w s‖ ≤ 1) (hd : 0 < δ) (hg : 0 < γ)
    (hbig : 4/(γ*δ) < ‖w i‖) (hoff : j ∉ thin (i,unitV (w i)) δ) :
    |s.2-j.2| ≤ γ := by
  obtain ⟨t,h₀,h₁,h⟩ := mem_openSegment_iff'.mp he
  have hpos : 0 < ‖w i‖ := lt_trans (by positivity) hbig
  have hl : δ < |det2 (unitV (w i)) (j-i)| :=
    lt_of_not_ge fun hle => hoff ⟨hj',hle⟩
  rw [unitV,det2_smul_left,det2_comm,abs_mul,abs_neg,abs_of_pos (inv_pos.mpr hpos),
    lt_inv_mul_iff₀ hpos] at hl
  have hn := normal_bound hw hi hj hs hi' hj' h₀ h₁ h hv hu
  have hclose : 1-t ≤ γ := by
    by_contra! hgt
    have hstrong := (div_lt_iff₀ (mul_pos hg hd)).mp hbig
    have h₁' := mul_lt_mul_of_pos_left hl hg
    have h₂' := mul_le_mul_of_nonneg_right hgt.le (abs_nonneg (det2 (j-i) (w i)))
    linarith only [hstrong,h₁',h₂',hn]
  rw [h,Prod.snd_add,Prod.smul_snd,Prod.smul_snd,smul_eq_mul,smul_eq_mul,
    show (1-t)*i.2 + t*j.2-j.2 = (1-t)*(i.2-j.2) by ring,abs_mul,abs_of_pos (sub_pos.mpr h₁)]
  exact (mul_le_of_le_one_right (sub_pos.mpr h₁).le (square_diff hi'.2 hj'.2)).trans hclose

end
end BLBC.Sweep
