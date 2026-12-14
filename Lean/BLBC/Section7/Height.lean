import BLBC.Section5.Lipschitz

/-!
# Sweep coverage for strictly increasing vertical weights

The symbolic crossings and cuts are independent of the vertical
weights. This version works for unshifted abscissas, including zero.
-/
namespace BLBC.Sweep.Second
open Classical Finset
noncomputable section

variable {P : Finset Pt} {t : Time} {c d r : Pt → ℝ} {i j k : Pt}

def total (P : Finset Pt) (r c : Pt → ℝ) := ∑ i ∈ P, c i * r i

lemma pivot (hr : ∀ i ∈ P, ∀ j ∈ P, X P i < X P j → r i < r j)
    (hm : MovesRight P c d) (hi : i ∈ P) (h : d i < c i) :
    ∃ k ∈ P, d k < c k ∧ (∀ j ∈ P, d j < c j → r j ≤ r k) ∧
      ∀ j ∈ P, c j < d j → r k < r j := by
  obtain ⟨k,hk,hmax⟩ := (P.filter fun i => d i < c i).exists_max_image r
    ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  obtain ⟨hk,hkc⟩ := mem_filter.mp hk
  exact ⟨k,hk,hkc,fun j hj hjc => hmax _ (mem_filter.mpr ⟨hj,hjc⟩),
    fun j hj hjc => hr _ hk _ hj (hm _ hk _ hj hkc hjc)⟩

lemma total_strict (hr : ∀ i ∈ P, ∀ j ∈ P, X P i < X P j → r i < r j)
    (hm : MovesRight P c d)
    (he : (∑ i ∈ P, c i) = ∑ i ∈ P, d i)
    (hi : i ∈ P) (h : d i < c i) : total P r c < total P r d := by
  obtain ⟨k,_,_,hl,hr⟩ := pivot hr hm hi h
  obtain ⟨j,hj,hj'⟩ := exists_gain he hi h
  have hlt : 0 < ∑ i ∈ P, (d i - c i) * (r i - r k) := by
    apply sum_pos'
    · intro p hp
      rcases lt_trichotomy (d p) (c p) with ha|ha|ha
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha.le)
          (sub_nonpos.mpr (hl p hp ha))
      · simp [ha]
      · exact mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr (hr _ hp ha).le)
    · exact ⟨j,hj,mul_pos (sub_pos.mpr hj') (sub_pos.mpr (hr j hj hj'))⟩
  simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, he, sub_self, sub_zero,
    sub_pos] at hlt
  exact hlt

lemma total_mono (hr : ∀ i ∈ P, ∀ j ∈ P, X P i < X P j → r i < r j)
    (hm : MovesRight P c d) (he : (∑ i ∈ P, c i) = ∑ i ∈ P, d i) :
    total P r c ≤ total P r d := by
  by_cases h : ∃ i ∈ P, d i < c i
  · obtain ⟨i,hi,h⟩ := h
    exact (total_strict hr hm he hi h).le
  push Not at h
  apply le_of_eq
  exact sum_congr rfl fun k hk => congrArg (· * r k) ((h _ hk).eq_of_not_lt fun e =>
    he.not_lt (sum_lt_sum h ⟨k,hk,e⟩))

lemma interpolate (r : Pt → ℝ) (hc : Box P c) (hd : Box P d)
    (hcg : Greedy P (score P t) c) (hdg : Greedy P (score P t) d)
    (he : (∑ i ∈ P, c i) = ∑ i ∈ P, d i)
    {v : ℝ} (h₁ : total P r c ≤ v) (h₂ : v ≤ total P r d) :
    ∃ b, Box P b ∧ Greedy P (score P t) b ∧
      (∑ i ∈ P, b i) = ∑ i ∈ P, c i ∧ total P r b = v := by
  rcases h₁.eq_or_lt with h|h
  · exact ⟨_,hc,hcg,rfl,h⟩
  let w := (v - total P r c) / (total P r d - total P r c)
  have hpos := sub_pos.mpr (h.trans_le h₂)
  have hw : 0 ≤ w := (div_pos (sub_pos.mpr h) hpos).le
  have hw' : 0 ≤ 1 - w := sub_nonneg.mpr
    ((div_le_one hpos).mpr (sub_le_sub_right h₂ _))
  refine ⟨fun i => (1-w)*c i + w*d i, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hc₀,hc₁⟩ := hc _ hi
    obtain ⟨hd₀,hd₁⟩ := hd _ hi
    exact ⟨add_nonneg (mul_nonneg hw' hc₀) (mul_nonneg hw hd₀),
      by nlinarith [mul_nonneg hw' (sub_nonneg.mpr hc₁),mul_nonneg hw (sub_nonneg.mpr hd₁)]⟩
  · intro i hi j hj hij hj'
    have hex : 0 < c j ∨ 0 < d j := by
      by_contra! hn
      exact hj'.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hw' hn.1)
        (mul_nonpos_of_nonneg_of_nonpos hw hn.2))
    dsimp only
    rcases hex with hp | hp
    · rw [hcg i hi j hj hij hp, greedy_cross hd hc hdg hcg he.symm hi hj hij hp]
      ring
    · rw [hdg i hi j hj hij hp, greedy_cross hc hd hcg hdg he hi hj hij hp]
      ring
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, he]; ring
  · have heq : w * (total P r d - total P r c) = v - total P r c :=
      div_mul_cancel₀ _ hpos.ne'
    simp only [total, add_mul, mul_assoc, sum_add_distrib, ← mul_sum] at heq ⊢
    linarith


/-- Every point of the Minkowski sum occurs as a prefix at some sweep time. At fixed horizontal
coordinate take the first event where the path can reach the target height. -/
theorem cover (r : Pt → ℝ) (hr : ∀ i ∈ P, ∀ j ∈ P, X P i < X P j → r i < r j)
    (hn : 2 ≤ P.card) (hc : Box P c) :
    ∃ t ∈ times P, ∃ d, Box P d ∧ Greedy P (score P t) d ∧
      (∑ i ∈ P, d i) = ∑ i ∈ P, c i ∧ total P r d = total P r c := by
  let u := ∑ i ∈ P, c i
  obtain ⟨hu,hu'⟩ := mass_bounds hc
  let A := (times P).filter fun t => ∃ d, Box P d ∧ Greedy P (score P t) d ∧
    (∑ i ∈ P, d i) = u ∧ total P r c ≤ total P r d
  have ha : A.Nonempty := by
    obtain ⟨t,ht,hmax⟩ := (times P).exists_max_image id (times_nonempty hn)
    obtain ⟨d,hd,he,hg⟩ := greedy_exists (fun i => -X P i) P u hu hu'
    have hm : MovesRight P c d := by
      intro i hi j hj h₁ h₂
      rcases lt_trichotomy (X P i) (X P j) with h|h|h
      · exact h
      · cases X_inj hi hj h
        exact (h₁.not_ge h₂.le).elim
      · have eq := hg _ hi _ hj (neg_lt_neg h) ((hc j hj).1.trans_lt h₂)
        exact (h₁.not_ge ((hc _ hi).2.trans eq.ge)).elim
    refine ⟨t,mem_filter.mpr ⟨ht,d,hd,?_,he,total_mono hr hm he.symm⟩⟩
    intro i hi j hj hsc
    apply hg i hi j hj
    apply neg_lt_neg
    rcases lt_trichotomy (X P i) (X P j) with h|h|h
    · exact ((hmax _ (mem_times hi hj h)).not_gt ((score_lt h).mp hsc)).elim
    · cases X_inj hi hj h
      exact (lt_irrefl _ hsc).elim
    · exact h
  obtain ⟨t,hta,hmin⟩ := A.exists_min_image id ha
  obtain ⟨ht,d,hd,hdg,he,hh⟩ := mem_filter.mp hta
  obtain ⟨b,hb,hbe,hbg⟩ := greedy_exists (fun i => toLex (score P t i, X P i)) P u hu hu'
  have hbt : Greedy P (score P t) b := fun i hi j hj h =>
    hbg i hi j hj (Prod.Lex.toLex_lt_toLex.mpr (.inl h))
  have hprev : ∀ i ∈ P, ∀ j ∈ P, X P i < X P j → t ≤ event P (i,j) → 0 < b j → b i = 1 := by
    intro i hi j hj h hle
    apply hbg i hi j hj
    rw [Prod.Lex.toLex_lt_toLex]
    exact hle.lt_or_eq.imp ((score_lt h).mpr) (fun e => ⟨(score_eq h).mpr e,h⟩)
  have hlo : total P r b ≤ total P r c := by
    by_contra! hgt
    have hx : ∃ s ∈ times P, s < t := by
      by_contra! hn'
      have hm : MovesRight P b c := by
        intro i hi j hj h₁ h₂
        rcases lt_trichotomy (X P i) (X P j) with h|h|h
        · exact h
        · cases X_inj hi hj h
          exact (h₁.not_ge h₂.le).elim
        · have eq := hprev j hj i hi h (hn' _ (mem_times hj hi h)) ((hc i hi).1.trans_lt h₁)
          exact (h₂.not_ge ((hc _ hj).2.trans eq.ge)).elim
      exact hgt.not_ge (total_mono hr hm hbe)
    obtain ⟨s,hs,hmax⟩ := ((times P).filter fun s => s < t).exists_max_image id
      (by simpa only [filter_nonempty_iff] using hx)
    obtain ⟨hs,hst⟩ := mem_filter.mp hs
    apply hst.not_ge
    apply hmin s
    refine mem_filter.mpr ⟨hs,b,hb,?_,hbe,hgt.le⟩
    intro i hi j hj hsc
    rcases lt_trichotomy (X P i) (X P j) with h|h|h
    · apply hprev i hi j hj h
      by_contra! hlt
      exact (hmax _ (mem_filter.mpr ⟨mem_times hi hj h,hlt⟩)).not_gt ((score_lt h).mp hsc)
    · cases X_inj hi hj h
      exact (lt_irrefl _ hsc).elim
    · exact hbt i hi j hj ((score_gt h).mpr (((score_gt h).mp hsc).trans hst))
  obtain ⟨f,hf,hfg,hfe,hfh⟩ := interpolate r hb hd hbt hdg (hbe.trans he.symm) hlo hh
  exact ⟨t,ht,f,hf,hfg,hfe.trans hbe,hfh⟩

end
end BLBC.Sweep.Second
