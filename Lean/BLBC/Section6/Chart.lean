import BLBC.Section6.Ordinal

/-!
# Explicit projective coordinates on the strip

Multiply both numerators and the common denominator in §6 by
`(b-a)(c-b)`. This avoids divisions by the two short gaps and
keeps both edge columns in the domain.
-/
namespace BLBC.Sweep.Stage
open Filter Topology Set
noncomputable section

def denom (s : Stage) (u : ℝ) := (s.c-u)*(s.b-s.a) + (u-s.a)*(s.c-s.b)
def horiz (s : Stage) (u : ℝ) := (u-s.a)*(s.c-s.b) / s.denom u
def scale (s : Stage) := 2*(s.b-s.a)*(s.c-s.b)/s.spanD
def vert (s : Stage) (u v : ℝ) := s.scale * (v - lineHeight (s.cuts 0) u) / s.denom u
def plot (s : Stage) (u : ℝ) (k : Param) := s.vert u (lineHeight (s.cuts k) u)

variable {s : Stage} {u v : ℝ}

lemma Valid.denom_pos (hs : s.Valid) (hu : u ∈ Icc s.a s.c) : 0 < s.denom u := by
  rcases hu.1.eq_or_lt with h|h
  · rw [← h,denom,sub_self,zero_mul,add_zero]
    exact mul_pos (sub_pos.mpr (hs.1.trans hs.2.1)) (sub_pos.mpr hs.1)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hs.1.le))
    (mul_pos (sub_pos.mpr h) (sub_pos.mpr hs.2.1))

lemma Valid.scale_pos (hs : s.Valid) : 0 < s.scale :=
  div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hs.1)) (sub_pos.mpr hs.2.1)) hs.2.2

lemma Valid.vert_strict (hs : s.Valid) (hu : u ∈ Icc s.a s.c) : StrictMono (s.vert u) :=
  fun _ _ h => div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) hs.scale_pos) (hs.denom_pos hu)

lemma Valid.horiz_mem (hs : s.Valid) (hu : u ∈ Icc s.a s.c) : s.horiz u ∈ Icc (0:ℝ) 1 := by
  have hp := hs.denom_pos hu
  exact ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hs.2.1.le)) hp.le,
    (div_le_one hp).mpr (le_add_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hs.1.le)))⟩

lemma Valid.horiz_strict (hs : s.Valid) : StrictMonoOn s.horiz (Icc s.a s.c) := by
  intro u hu v hv h
  apply (div_lt_div_iff₀ (hs.denom_pos hu) (hs.denom_pos hv)).mpr
  have hp := mul_pos (mul_pos (sub_pos.mpr hs.1) (sub_pos.mpr hs.2.1))
    (mul_pos (sub_pos.mpr (hs.1.trans hs.2.1)) (sub_pos.mpr h))
  unfold denom
  linarith only [hp]

lemma Valid.columns (hs : s.Valid) :
    s.horiz s.a = 0 ∧ s.horiz s.b = 1/2 ∧ s.horiz s.c = 1 := by
  refine ⟨by simp [horiz],?_,?_⟩
  · have hp := hs.denom_pos ⟨hs.1.le,hs.2.1.le⟩
    rw [horiz,div_eq_div_iff hp.ne' (by norm_num)]
    unfold denom
    ring
  · have hp := hs.denom_pos ⟨(hs.1.trans hs.2.1).le,le_rfl⟩
    rw [horiz,div_eq_one_iff_eq hp.ne']
    simp [denom]

@[simp] lemma plot_zero (s : Stage) (u : ℝ) : s.plot u 0 = 0 := by simp [plot,vert]

lemma Valid.plot_eq (hs : s.Valid) (hu : u ∈ Icc s.a s.c) (k : Param) :
    s.plot u k = 2*(1-s.horiz u)*s.leftVal k + 2*s.horiz u*s.rightVal k := by
  have hd := hs.denom_pos hu
  have hD := hs.2.2
  have hl := sub_pos.mpr (hs.1.trans hs.2.1)
  unfold plot vert scale leftVal rightVal horiz γ delta
  field_simp
  unfold lineHeight denom
  ring

end
end BLBC.Sweep.Stage
