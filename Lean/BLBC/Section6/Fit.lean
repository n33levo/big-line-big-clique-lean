import BLBC.Section6.Matrix
import BLBC.Section6.Retain

/-!
# The final vertical adjustment
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set
noncomputable section

def Stage.capHeight (s : Stage) := max 1 (max (2*s.leftVal 1) (2*s.rightVal 1))
def Stage.fit (s : Stage) (A : Finset Pt) := s.transform A s.capHeight⁻¹

lemma Stage.cap_pos (s : Stage) : 0 < s.capHeight := zero_lt_one.trans_le (le_max_left _ _)

lemma Stage.Valid.plot_le {s : Stage} (hs : s.Valid) {u : ℝ} (hu : u ∈ Icc s.a s.c) :
    s.plot u 1 ≤ s.capHeight := by
  have hl : 2*s.leftVal 1 ≤ s.capHeight := (le_max_left _ _).trans (le_max_right _ _)
  have hr : 2*s.rightVal 1 ≤ s.capHeight := (le_max_right _ _).trans (le_max_right _ _)
  have hp := hs.horiz_mem hu
  rw [hs.plot_eq hu]
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp.2),
    mul_le_mul_of_nonneg_left hr hp.1]

lemma Stage.Valid.fit_mem {s : Stage} (hs : s.Valid) {A : Finset Pt} {p : Pt}
    (hu : X A p ∈ Icc s.a s.c) (hl : lineHeight (s.cuts 0) (X A p) ≤ p.2)
    (hr : p.2 < lineHeight (s.cuts 1) (X A p)) : s.fit A p ∈ square := by
  have hn : 0 ≤ s.vert (X A p) p.2 := (s.plot_zero _).symm.trans_le
    ((hs.vert_strict hu).monotone hl)
  have h' : s.vert (X A p) p.2 ≤ s.capHeight := (hs.vert_strict hu hr).le.trans (hs.plot_le hu)
  exact ⟨hs.horiz_mem hu,mul_nonneg (inv_nonneg.mpr s.cap_pos.le) hn,
    (inv_mul_le_iff₀ s.cap_pos).mpr (by simpa using h')⟩

lemma OrdinalLimits.cap {S : ℕ → Stage} (ho : OrdinalLimits S) :
    Tendsto (fun n => (S n).capHeight) atTop (𝓝 1) := by
  have hl := (ho 1).1.const_mul 2
  have hr := (ho 1).2.const_mul 2
  have ht := (tendsto_const_nhds (x := (1:ℝ))).max (hl.max hr)
  norm_num at ht
  exact ht

lemma OrdinalLimits.fit_level {S : ℕ → Stage} (ho : OrdinalLimits S)
    (hv : ∀ᶠ n in atTop, (S n).Valid) (q : ℚ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ u ∈ Icc (S n).a (S n).c,
      |(S n).capHeight⁻¹ * (S n).plot u (level q) - q| < δ := by
  have h := (ho.cap.inv₀ one_ne_zero).mul_const (q:ℝ)
  rw [inv_one,one_mul] at h
  filter_upwards [ho.uniform_level hv q (half_pos hd),
    Metric.tendsto_nhds.mp h _ (half_pos hd)] with n hu ht u hx
  rw [Real.dist_eq] at ht
  have hp : 0 ≤ (S n).capHeight⁻¹ := (inv_pos.mpr (S n).cap_pos).le
  have hl : (S n).capHeight⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
  rw [show (S n).capHeight⁻¹ * (S n).plot u (level q) - (q:ℝ) =
    (S n).capHeight⁻¹ * ((S n).plot u (level q) - q) + ((S n).capHeight⁻¹ * q - q) by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg hp]
  exact (add_lt_add ((mul_le_of_le_one_left (abs_nonneg _) hl).trans_lt (hu u hx)) ht).trans_eq
    (add_halves _)

variable {A : ℕ → Finset Pt} {l : CutFamily} {P : Measure Pt} {x z y a b : ℝ}

lemma strip_margin (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hc : ColumnRanks P x z y) (ha : x < a) (hb : b < y) :
    ∀ᶠ n in atTop, ∀ p ∈ A n, R (A n) p ∈ Icc a b →
      X (A n) p ∈ Icc (abscissa (A n) x) (abscissa (A n) y) := by
  obtain ⟨hx,hxz,hzy,hy⟩ := hc.1
  obtain ⟨h₁,t₁⟩ := column_limit hn ⟨hx,hxz.trans (hzy.trans hy)⟩
  obtain ⟨h₃,t₃⟩ := column_limit hn ⟨(hx.trans hxz).trans hzy,hy⟩
  filter_upwards [h₁,h₃,t₁.eventually_lt_const ha,t₃.eventually_const_lt hb]
    with n h h' hl hr p hp hm
  exact ⟨((R_strict_iff h hp).mp (hl.trans_le hm.1)).le,
    ((R_strict_iff hp h').mp (hm.2.trans_lt hr)).le⟩

theorem fit_square (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hc : ColumnRanks P x z y) (hr : Respects A l P x z y) (ha : x < a) (hb : b < y) :
    ∀ᶠ n in atTop, ∀ p ∈ retain (A n) (l n) (Icc a b),
      (stage (A n) (l n) x z y).fit (A n) p ∈ square := by
  filter_upwards [(actual_ordinal hn hc hr).1,strip_margin hn hc ha hb] with n hv hm p hp
  obtain ⟨hp',hI,hl,hu⟩ := mem_band.mp hp
  exact hv.fit_mem (hm p hp' hI) hl hu

end
end BLBC.Sweep
