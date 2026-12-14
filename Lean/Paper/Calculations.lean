import Paper.FirstMoment
import BLBC.Section6.Chart

/-! Differential calculations on pages 4 and 15 of view.pdf. -/
namespace BLBC.Paper
open Set
noncomputable section

private lemma coord {p : ℝ → Pt} {w : Pt} (h : HasDerivAt p w 0) :
    HasDerivAt (fun t => (p t).1) w.1 0 ∧ HasDerivAt (fun t => (p t).2) w.2 0 :=
  ⟨by simpa using h.hasFDerivAt.fst.hasDerivAt, by simpa using h.hasFDerivAt.snd.hasDerivAt⟩

/-- Differentiate along arbitrary paths through a collinear triple, as in (3.1). -/
theorem derivative_incidence {i j s : ℝ → Pt} {u v w : Pt} {θ : ℝ}
    (hi : HasDerivAt i u 0) (hj : HasDerivAt j v 0) (hs : HasDerivAt s w 0)
    (hc : s 0 = (1 - θ) • i 0 + θ • j 0) :
    HasDerivAt (fun t => det2 (j t - i t) (s t - i t))
      (det2 (j 0 - i 0) (w - (1 - θ) • u - θ • v)) 0 := by
  obtain ⟨ix,iy⟩ := coord hi
  obtain ⟨jx,jy⟩ := coord hj
  obtain ⟨sx,sy⟩ := coord hs
  convert ((jx.sub ix).mul (sy.sub iy)).sub ((jy.sub iy).mul (sx.sub ix)) using 1
  · rfl
  simp only [Pi.sub_apply, hc, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The bottom-right entry c of the generator is arbitrary. Subtracting cI
from the generator leaves exactly the normalized field (3.2). -/
theorem derivative_generator (d₁ d₂ a b u v e f c : ℝ) (p : Pt) :
    HasDerivAt (fun t : ℝ =>
      ((p.1 + t * (d₁ + a*p.1 + b*p.2)) / (1 + t * (c - (e*p.1 + f*p.2))),
       (p.2 + t * (d₂ + u*p.1 + v*p.2)) / (1 + t * (c - (e*p.1 + f*p.2)))))
      (projField d₁ d₂ (a-c) b u (v-c) e f p) 0 := by
  have ht := hasDerivAt_id' (0 : ℝ)
  have hd := (ht.mul_const (c - (e*p.1 + f*p.2))).const_add 1
  have hz : 1 + 0 * (c - (e*p.1 + f*p.2)) ≠ 0 := by simp
  convert ((((ht.mul_const (d₁ + a*p.1 + b*p.2)).const_add p.1).div hd hz).prodMk
    (((ht.mul_const (d₂ + u*p.1 + v*p.2)).const_add p.2).div hd hz)) using 1
  ext <;> simp [projField] <;> ring

theorem derivative_projectivity (d₁ d₂ a b u v e f : ℝ) (p : Pt) :
    HasDerivAt (fun t : ℝ =>
      ((p.1 + t * (d₁ + a*p.1 + b*p.2)) / (1 - t * (e*p.1 + f*p.2)),
       (p.2 + t * (d₂ + u*p.1 + v*p.2)) / (1 - t * (e*p.1 + f*p.2))))
      (projField d₁ d₂ a b u v e f p) 0 := by
  simpa only [sub_zero, zero_sub, mul_neg, ← sub_eq_add_neg] using derivative_generator d₁ d₂ a b u v e f 0 p

def omega (γ s : ℝ) : ℝ := (1-s)/(1-γ) + s/γ
def chartX (γ s : ℝ) : ℝ := (s/γ) / omega γ s

/-- §7, step 3. The endpoints are included in this derivative calculation. -/
theorem chart_derivative {γ s : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    0 < omega γ s ∧ HasDerivAt (chartX γ) (1/(γ*(1-γ)*(omega γ s)^2)) s ∧
      0 < 1/(γ*(1-γ)*(omega γ s)^2) := by
  have hg := hγ.1
  have hd := sub_pos.mpr hγ.2
  have hw : 0 < omega γ s := by
    rcases hs.1.eq_or_lt with h|h
    · rw [← h,omega]
      simp [hd]
    exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr hs.2) hd.le) (div_pos h hg)
  refine ⟨hw, ?_, by positivity⟩
  have hn := (hasDerivAt_id' s).div_const γ
  have hω : HasDerivAt (omega γ) ((-1)/(1-γ)+1/γ) s :=
    (((hasDerivAt_id' s).const_sub 1).div_const (1-γ)).add hn
  convert hn.div hω hw.ne' using 1
  · rfl
  field_simp
  unfold omega
  field_simp
  ring

theorem chart_columns {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) :
    chartX γ 0 = 0 ∧ chartX γ γ = 1/2 ∧ chartX γ 1 = 1 := by
  have hg := hγ.1.ne'
  have hd := (sub_pos.mpr hγ.2).ne'
  simp [chartX, omega, hg, hd]
  norm_num

open Sweep in
/-- The formula on page 15 and the cleared-denominator chart used to
transport the actual configuration agree, in both coordinates. -/
theorem chart_formula {a : Stage} (ha : a.Valid) {x : ℝ} (hx : x ∈ Icc a.a a.c) (y : ℝ) :
    let s := (x-a.a)/(a.c-a.a)
    a.horiz x = chartX a.γ s ∧
    a.vert x y = 2 * (y - lineHeight (a.cuts 0) x) / (a.spanD * omega a.γ s) := by
  let s := (x-a.a)/(a.c-a.a)
  have hab := sub_pos.mpr ha.1
  have hbc := sub_pos.mpr ha.2.1
  have hac := sub_pos.mpr (ha.1.trans ha.2.1)
  have hh := ha.2.2
  have he : 1 - a.γ = (a.c-a.b)/(a.c-a.a) := by unfold Stage.γ; field_simp; ring
  have hw : omega a.γ s = a.denom x / ((a.b-a.a)*(a.c-a.b)) := by
    unfold omega
    rw [he]
    unfold Stage.γ Stage.denom s
    field_simp
    ring
  have hd := ha.denom_pos hx
  change a.horiz x = chartX a.γ s ∧ a.vert x y = _ / (_ * omega a.γ s)
  unfold chartX
  rw [hw]
  unfold Stage.horiz Stage.vert Stage.scale Stage.γ s
  constructor <;> field_simp

end
end BLBC.Paper
