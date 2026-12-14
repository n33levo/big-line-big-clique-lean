import BLBC.Section6.Fit

/-!
# Comparing the transformed height events with the retained bands
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set
noncomputable section

def mark (A : Finset Pt) (l : Param → Pt) (x z y : ℝ) (p : Pt) : ℝ × Pt :=
  (R A p,(stage A l x z y).fit A p)

def rankHeight (m : ℝ × Pt) : Pt := (m.1,m.2.2)

lemma rankHeight_cont : Continuous rankHeight := by unfold rankHeight; fun_prop

lemma Stage.Valid.fit_lt {s : Stage} (hs : s.Valid) {A : Finset Pt} {p : Pt}
    (hu : X A p ∈ Icc s.a s.c) (k : Param) :
    (s.fit A p).2 < s.capHeight⁻¹ * s.plot (X A p) k ↔
      p.2 < lineHeight (s.cuts k) (X A p) := by
  rw [fit,transform,plot,mul_lt_mul_iff_right₀ (inv_pos.mpr s.cap_pos)]
  exact (hs.vert_strict hu).lt_iff_lt

variable {A : ℕ → Finset Pt} {l : CutFamily} {P : Measure Pt} {x z y a b t : ℝ} {q : ℚ}

theorem level_lower (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hc : ColumnRanks P x z y) (hr : Respects A l P x z y) (ha : x < a) (hb : b < y)
    (r : ℝ) (hq : q ≤ 1) (hqt : (q:ℝ) < t) :
    ∀ᶠ n in atTop, ∀ p ∈ band (A n) (l n) (Icc a (min r b)) 0 q,
      p ∈ retain (A n) (l n) (Icc a b) ∧
      mark (A n) (l n) x z y p ∈ rankHeight ⁻¹' (Iic r ×ˢ Iic t) := by
  obtain ⟨hv,ho⟩ := actual_ordinal hn hc hr
  have he : ∀ᶠ n in atTop, ∀ p ∈ A n, R (A n) p ∈ Icc x y →
      lineHeight (l n (level q)) (X (A n) p) ≤ lineHeight (l n (level 1)) (X (A n) p) := by
    rcases hq.eq_or_lt with h|h
    · subst q; exact Eventually.of_forall fun _ _ _ _ => le_rfl
    filter_upwards [nested hn hc hr h] with n h' p hp hmem
    exact (h' p hp hmem).le
  filter_upwards [hv,strip_margin hn hc ha hb,he,ho.fit_level hv q (sub_pos.mpr hqt)]
    with n hs hm hle hlevel p hp
  obtain ⟨hp',⟨hl,hu⟩,h₀,h₁⟩ := mem_band.mp hp
  obtain ⟨h₁',h₂'⟩ := le_min_iff.mp hu
  have hstrip := hm p hp' ⟨hl,h₂'⟩
  have hv' := (hs.fit_lt hstrip (level q)).mpr h₁
  have hh := (abs_lt.mp (hlevel _ hstrip)).2
  refine ⟨mem_band.mpr ⟨hp',⟨hl,h₂'⟩,h₀,h₁.trans_le (hle p hp'
    ⟨ha.le.trans hl,h₂'.trans hb.le⟩)⟩,h₁',hv'.le.trans ?_⟩
  exact ((sub_lt_sub_iff_right _).mp hh).le

theorem level_upper (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hc : ColumnRanks P x z y) (hr : Respects A l P x z y) (ha : x < a) (hb : b < y)
    (r : ℝ) (htq : t < (q:ℝ)) :
    ∀ᶠ n in atTop, ∀ p ∈ retain (A n) (l n) (Icc a b),
      mark (A n) (l n) x z y p ∈ rankHeight ⁻¹' (Iio r ×ˢ Iio t) →
      p ∈ band (A n) (l n) (Icc a (min r b)) 0 q := by
  obtain ⟨hv,ho⟩ := actual_ordinal hn hc hr
  filter_upwards [hv,strip_margin hn hc ha hb,ho.fit_level hv q (sub_pos.mpr htq)]
    with n hs hm hlevel p hp h
  obtain ⟨hp',hI,h₀,_⟩ := mem_band.mp hp
  have hstrip := hm p hp' hI
  have hh := (abs_lt.mp (hlevel _ hstrip)).1
  have ht : ((stage (A n) (l n) x z y).fit (A n) p).2 < t := h.2
  refine mem_band.mpr ⟨hp',⟨hI.1,le_min (le_of_lt h.1) hI.2⟩,h₀,
    (hs.fit_lt hstrip (level q)).mp (ht.trans ?_)⟩
  linarith only [hh]

lemma level_full (A : Finset Pt) (l : Param → Pt) (x z y a b r t : ℝ) (p : Pt)
    (hp : p ∈ retain A l (Icc a b)) (h : mark A l x z y p ∈ rankHeight ⁻¹' (Iio r ×ˢ Iio t)) :
    p ∈ band A l (Icc a (min r b)) 0 1 := by
  obtain ⟨hp',hI,h₀,h₁⟩ := mem_band.mp hp
  exact mem_band.mpr ⟨hp',⟨hI.1,le_min (le_of_lt h.1) hI.2⟩,h₀,h₁⟩

end
end BLBC.Sweep
