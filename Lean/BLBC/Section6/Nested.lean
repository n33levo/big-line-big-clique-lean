import BLBC.Section6.Recovery

/-!
# Nested diagonal cuts on the entire inner rank interval
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset Set Classical
noncomputable section

def band (A : Finset Pt) (l : Param → Pt) (U : Set ℝ) (a b : ℚ) :=
  A.filter fun p => R A p ∈ U ∧ lineHeight (l (level a)) (X A p) ≤ p.2 ∧
    p.2 < lineHeight (l (level b)) (X A p)

@[simp] lemma mem_band {A : Finset Pt} {l : Param → Pt} {U : Set ℝ} {a b : ℚ} {p : Pt} :
    p ∈ band A l U a b ↔ p ∈ A ∧ R A p ∈ U ∧ lineHeight (l (level a)) (X A p) ≤ p.2 ∧
    p.2 < lineHeight (l (level b)) (X A p) := mem_filter

variable {A : ℕ → Finset Pt} {l : CutFamily} {P : Measure Pt} {x z y : ℝ}

lemma higher_left {v w : ℕ → Pt}
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hx : x ∈ Ioo (0:ℝ) 1) (h : HigherNear A v w x) :
    ∀ᶠ n in atTop, ∃ p ∈ A n, R (A n) p < x ∧
      lineHeight (v n) (X (A n) p) < lineHeight (w n) (X (A n) p) := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt hx.1 ha)
  obtain ⟨hm,ht⟩ := column_limit hn ⟨(le_max_left _ _).trans_lt hu,hu'.trans hx.2⟩
  filter_upwards [he,hm,ht.eventually (Ioo_mem_nhds ((le_max_right _ _).trans_lt hu) hu')]
    with n hs hp hr
  exact ⟨_,hp,hr.2,hs _ hp ⟨hr.1,hr.2.trans hb⟩⟩

lemma higher_right {v w : ℕ → Pt}
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hx : x ∈ Ioo (0:ℝ) 1) (h : HigherNear A v w x) :
    ∀ᶠ n in atTop, ∃ p ∈ A n, x < R (A n) p ∧
      lineHeight (v n) (X (A n) p) < lineHeight (w n) (X (A n) p) := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min hx.2 hb)
  obtain ⟨hm,ht⟩ := column_limit hn ⟨hx.1.trans hu,hu'.trans_le (min_le_left _ _)⟩
  filter_upwards [he,hm,ht.eventually (Ioo_mem_nhds hu (hu'.trans_le (min_le_right _ _)))]
    with n hs hp hr
  exact ⟨_,hp,hr.1,hs _ hp ⟨ha.trans hr.1,hr.2⟩⟩

theorem nested (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hc : ColumnRanks P x z y) (hr : Respects A l P x z y) {a b : ℚ} (hab : a < b) :
    ∀ᶠ n in atTop, ∀ p ∈ A n, R (A n) p ∈ Icc x y →
      lineHeight (l n (level a)) (X (A n) p) < lineHeight (l n (level b)) (X (A n) p) := by
  obtain ⟨hx,hxz,hzy,hy⟩ := hc.1
  have hxy := hxz.trans hzy
  have h₁ := hr x hc.2.1 (level a) (level b) (hc.left hab)
  have h₂ := hr y hc.2.2.2.1 (level a) (level b) (hc.right hab)
  filter_upwards [higher_left hn ⟨hx,hxy.trans hy⟩ h₁,
    higher_right hn ⟨hx.trans hxy,hy⟩ h₂] with n hl hu p hp h
  obtain ⟨i,hi,hi',h₁'⟩ := hl
  obtain ⟨k,hk,hk',h₂'⟩ := hu
  exact between_heights ((R_strict_iff hi hp).mp (hi'.trans_le h.1))
    ((R_strict_iff hp hk).mp (h.2.trans_lt hk')) h₁' h₂'

end
end BLBC.Sweep
