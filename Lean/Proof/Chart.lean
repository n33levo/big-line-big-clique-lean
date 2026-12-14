import Paper.Calculations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Page 15. Use the derivative of the printed fractional linear
coordinate to compare columns of the configuration. -/
namespace BLBC.Sweep.AsWritten
open BLBC.Paper Set
noncomputable section
set_option maxHeartbeats 850000

variable {s : Stage} {u : ℝ}
lemma scale_mem (hs : s.Valid) (hu : u ∈ Icc s.a s.c) :
    (u - s.a)/(s.c - s.a) ∈ Icc (0 : ℝ) 1 := by
  have hd := sub_pos.mpr (hs.1.trans hs.2.1)
  exact ⟨div_nonneg (sub_nonneg.mpr hu.1) hd.le,
    (div_le_one hd).mpr (by linarith [hu.2])⟩

lemma horiz_strict (hs : s.Valid) : StrictMonoOn s.horiz (Icc s.a s.c) := by
  have hm : StrictMonoOn (chartX s.γ) (Icc (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun x hx => (chart_derivative hs.gamma hx).2.1.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_,hd,hp⟩ := chart_derivative hs.gamma (interior_subset hx)
      rwa [hd.deriv]
  intro x hx y hy h
  rw [(chart_formula hs hx 0).1,(chart_formula hs hy 0).1]
  exact hm (scale_mem hs hx) (scale_mem hs hy)
    (div_lt_div_of_pos_right (sub_lt_sub_right h _) (sub_pos.mpr (hs.1.trans hs.2.1)))

lemma vert_strict (hs : s.Valid) (hu : u ∈ Icc s.a s.c) : StrictMono (s.vert u) := by
  intro x y h
  rw [(chart_formula hs hu x).2,(chart_formula hs hu y).2]
  have hp := (chart_derivative hs.gamma (scale_mem hs hu)).1
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (by norm_num))
    (mul_pos hs.2.2 hp)

lemma columns (hs : s.Valid) :
    s.horiz s.a = 0 ∧ s.horiz s.b = 1/2 ∧ s.horiz s.c = 1 := by
  have h := hs.1.trans hs.2.1
  have hd := (sub_pos.mpr h).ne'
  rw [(chart_formula hs (left_mem_Icc.mpr h.le) 0).1,
    (chart_formula hs (show s.b ∈ Icc s.a s.c from ⟨hs.1.le,hs.2.1.le⟩) 0).1,
    (chart_formula hs (right_mem_Icc.mpr h.le) 0).1, sub_self,zero_div,div_self hd]
  exact chart_columns hs.gamma

lemma horiz_mem (hs : s.Valid) (hu : u ∈ Icc s.a s.c) : s.horiz u ∈ Icc (0:ℝ) 1 := by
  have h := (hs.1.trans hs.2.1).le
  have hm := (horiz_strict hs).monotoneOn
  rw [← (columns hs).1,← (columns hs).2.2]
  exact ⟨hm (left_mem_Icc.mpr h) hu hu.1,hm hu (right_mem_Icc.mpr h) hu.2⟩

end
end BLBC.Sweep.AsWritten
