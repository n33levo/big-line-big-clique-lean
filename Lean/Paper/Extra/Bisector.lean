import Manuscript.Polar
import BLBC.Section6.Interval

/-! Lemma 7.1, p. 13. The bisecting direction is obtained by adding the
two unit vectors and normalizing. The second vector is its quarter turn. -/
namespace BLBC.Sweep.Paper.Cone
open MeasureTheory Set Manuscript.Atoms
noncomputable section
set_option maxHeartbeats 1000000

def turn (b : Pt) : Pt := (-b.2, b.1)
def slope (b d : Pt) : ℝ := dot (turn b) d / dot b d

lemma unit_dot (v : Pt) : dot (unit v) (unit v) = 1 := by
  simpa only [dot, sq] using unit_sq v

lemma bound {u v : Pt} (hu : dot u u = 1) (hv : dot v v = 1) :
    |dot u v| ≤ 1 := by
  have h : (dot u v)^2 + (det2 u v)^2 = dot u u * dot v v := by unfold dot det2; ring
  rw [hu,hv] at h
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (det2 u v)]

lemma det_unit {u v : Pt} (hu : u ≠ 0) (hv : v ≠ 0) :
    det2 (unit u) (unit v) = (length u)⁻¹ * (length v)⁻¹ * det2 u v := by
  simp only [unit,ite_eq_right hu,ite_eq_right hv,det2,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma det_pos {u v : Pt} (h : 0 < det2 u v) : 0 < det2 (unit u) (unit v) := by
  have hu : u ≠ 0 := by rintro rfl; simp [det2] at h
  have hv : v ≠ 0 := by rintro rfl; simp [det2] at h
  rw [det_unit hu hv]
  exact mul_pos (mul_pos (inv_pos.mpr (lt_of_le_of_ne (length_nn u) (length_pos hu).symm))
    (inv_pos.mpr (lt_of_le_of_ne (length_nn v) (length_pos hv).symm))) h

theorem bisector {u v : Pt} (hu : dot u u = 1) (hv : dot v v = 1) (h : 0 < det2 u v) :
    ∃ b : Pt, dot b b = 1 ∧ dot (turn b) (turn b) = 1 ∧ det2 b (turn b) = 1 ∧
      dot b u = dot b v ∧ 0 < dot b u ∧
      ∀ d : Pt, dot d d = 1 → 0 ≤ det2 u d → 0 ≤ det2 d v →
        dot b u ≤ dot b d ∧ |slope b d| ≤ 1 / dot b u := by
  have hne : u+v ≠ 0 := by
    intro he
    have e : det2 u (u+v) = det2 u v := by simp [det2]; ring
    rw [he] at e
    simp [det2] at e
    exact h.ne (by simpa [det2] using e)
  have hc : 0 < 1 + dot u v := by
    have hd : (dot u v)^2 + (det2 u v)^2 = dot u u * dot v v := by unfold dot det2; ring
    rw [hu,hv] at hd
    nlinarith [sq_pos_of_pos h]
  let b := unit (u+v)
  have hk : 0 < (length (u+v))⁻¹ :=
    inv_pos.mpr (lt_of_le_of_ne (length_nn _) (length_pos hne).symm)
  have e (d : Pt) : dot b d = (length (u+v))⁻¹ * (dot u d + dot v d) := by
    simp only [b,unit,ite_eq_right hne,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Prod.fst_add,Prod.snd_add]
    ring
  have eb : dot b b = 1 := unit_dot _
  have et : dot (turn b) (turn b) = 1 := by
    rw [← eb]
    unfold turn dot
    simp
    ring
  have eq : dot v u = dot u v := by unfold dot; ring
  have eb' : dot b u = (length (u+v))⁻¹ * (1 + dot u v) := by rw [e,hu,eq]
  have hbu := eb'.trans_gt (mul_pos hk hc)
  refine ⟨b,eb,et,?_,?_,hbu,?_⟩
  · rw [← eb]
    simp [turn,dot,det2]
  · rw [eb',e,hv,add_comm (dot u v)]
  intro d hd hl hr
  have hsum : det2 u v ≤ det2 d v + det2 u d := by
    have hs : dot d d * det2 u v = dot u d * det2 d v + dot v d * det2 u d := by
      unfold dot det2; ring
    rw [hd,one_mul] at hs
    rw [hs]
    exact add_le_add (mul_le_of_le_one_left hr (abs_le.mp (bound hu hd)).2)
      (mul_le_of_le_one_left hl (abs_le.mp (bound hv hd)).2)
  have hlo : dot b u ≤ dot b d := by
    rw [eb',e]
    apply mul_le_mul_of_nonneg_left _ hk.le
    apply le_of_mul_le_mul_right _ h
    refine (mul_le_mul_of_nonneg_left hsum hc.le).trans ?_
    apply le_of_eq
    unfold dot det2 at *
    linear_combination -(d.1 * v.2 - d.2 * v.1) * hu - (u.1 * d.2 - u.2 * d.1) * hv
  refine ⟨hlo,?_⟩
  rw [slope,abs_div,abs_of_pos (hbu.trans_le hlo)]
  rw [div_le_div_iff₀ (hbu.trans_le hlo) hbu,one_mul]
  exact (mul_le_of_le_one_left hbu.le (bound et hd)).trans hlo

theorem determinant {b d e : Pt} (hb : dot b b = 1) (hd : 0 < dot b d) (he : 0 < dot b e) :
    det2 d e = (slope b e - slope b d) * dot b d * dot b e := by
  unfold slope
  field_simp
  simp only [turn,dot,det2] at *
  linear_combination -(d.1 * e.2 - d.2 * e.1) * hb

end
end BLBC.Sweep.Paper.Cone
