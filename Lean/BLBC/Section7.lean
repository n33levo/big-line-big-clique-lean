import BLBC.Extend

/-!
# Section 7, finite part: the quantile normalization is nondegenerate

The manuscript (§7.1, "For large `n` the minimum is positive") argues: every label has at least
`n / B₀ - O(1)` hidden partners (the anchor inequality on both sides); a chosen blocker serves at
most `L` partners of a fixed anchor; so if at most `η n` velocities are nonzero, some anchor-partner
pairs with vanishing partner and blocker velocities remain in two different directions, and
`(2.1)` forces the anchor's velocity to vanish.

We prove the finite statement behind this: if the nonzero velocities of a motion of an admissible
configuration are confined to a set `Z` with `B₀ ((L+1)|Z| + L + 2Δ + 2) ≤ |P| - 1`, then the
motion vanishes identically.  (With `|Z| ≤ η n` and `η < 1/(100 B₀ (L+1))` the hypothesis holds
for all large `n`.)
-/

namespace BLBC

/-- `⌊(a + b)/B⌋ ≤ ⌊a/B⌋ + ⌊b/B⌋ + 1`. -/
theorem add_div_le_div_add_div_add_one (a b B : ℕ) (hB : 0 < B) :
    (a + b) / B ≤ a / B + b / B + 1 := by
  have ha := Nat.div_add_mod a B
  have hb := Nat.div_add_mod b B
  have hra := Nat.mod_lt a hB
  have hrb := Nat.mod_lt b hB
  have : (a + b) / B < a / B + b / B + 2 := by
    rw [Nat.div_lt_iff_lt_mul hB]
    nlinarith
  omega

/-- **Every point has many hidden partners** (anchor inequality on both lexicographic sides). -/
theorem many_hidden_partners {L t Δ B₀ : ℕ} (hB₀ : ThmBound L t Δ B₀) (hB₀pos : 0 < B₀)
    {P : Finset Pt} {Del : SimpleGraph Pt} (hadm : Admissible L t Δ P Del) {p : Pt}
    (hp : p ∈ P) :
    ∃ Hd ⊆ P.erase p, (∀ q ∈ Hd, ¬ Visible P p q) ∧ (P.card - 1) / B₀ ≤ Hd.card + 2 * Δ + 1 := by
  classical
  obtain ⟨hL, hD, hno⟩ := hadm
  set D' := P.filter (fun q => toLex q ≤ toLex p) with hD'
  set Lf := P.filter (fun q => toLex q < toLex p) with hLf
  have hD'lex : LexDownClosed P D' := by
    refine ⟨Finset.filter_subset _ _, fun x hx y hy hxy => ?_⟩
    exact Finset.mem_filter.2 ⟨hx, hxy.trans (Finset.mem_filter.1 hy).2⟩
  have hLflex : LexDownClosed P Lf := by
    refine ⟨Finset.filter_subset _ _, fun x hx y hy hxy => ?_⟩
    exact Finset.mem_filter.2 ⟨hx, lt_of_le_of_lt hxy (Finset.mem_filter.1 hy).2⟩
  have hLfbc := hLflex.blockerClosed (blockerClosed_self P)
  have hRbc := hD'lex.sdiff_blockerClosed (blockerClosed_self P)
  have hpLf : p ∉ Lf := fun h => lt_irrefl _ (Finset.mem_filter.1 h).2
  have hpR : p ∉ P \ D' := fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_filter.2 ⟨hp, le_rfl⟩)
  have hD'eq : D' = insert p Lf := by
    ext q
    simp only [hD', hLf, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hle⟩
      rcases eq_or_lt_of_le hle with h | h
      · exact Or.inl (toLex.injective h)
      · exact Or.inr ⟨hq, h⟩
    · rintro (rfl | ⟨hq, h⟩)
      · exact ⟨hp, le_rfl⟩
      · exact ⟨hq, h.le⟩
  have hcard : Lf.card + (P \ D').card = P.card - 1 := by
    rw [Finset.card_sdiff_of_subset hD'lex.1, hD'eq, Finset.card_insert_of_notMem hpLf]
    have : Lf.card + 1 ≤ P.card := by
      rw [← Finset.card_insert_of_notMem hpLf, ← hD'eq]
      exact Finset.card_le_card hD'lex.1
    omega
  obtain ⟨H₁, hH₁, hH₁vis, hH₁card⟩ := anchor hB₀ hL hD hno hp hLfbc hpLf
  obtain ⟨H₂, hH₂, hH₂vis, hH₂card⟩ := anchor hB₀ hL hD hno hp hRbc hpR
  have hdisj : Disjoint H₁ H₂ := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have h1 := (Finset.mem_filter.1 (hH₁ hq1)).2
    have h2 := (Finset.mem_sdiff.1 (hH₂ hq2)).2
    exact h2 (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (hH₁ hq1)).1, h1.le⟩)
  refine ⟨H₁ ∪ H₂, ?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · exact Finset.mem_erase.2 ⟨fun h => hpLf (h ▸ hH₁ hq), (Finset.mem_filter.1 (hH₁ hq)).1⟩
    · exact Finset.mem_erase.2 ⟨fun h => hpR (h ▸ hH₂ hq), (Finset.mem_sdiff.1 (hH₂ hq)).1⟩
  · intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · exact hH₁vis q hq
    · exact hH₂vis q hq
  · rw [Finset.card_union_of_disjoint hdisj]
    have := add_div_le_div_add_div_add_one Lf.card (P \ D').card B₀ hB₀pos
    rw [hcard] at this
    omega

/-- **Finite core of §7.1.**  A motion of an admissible configuration whose nonzero velocities
lie in a set `Z` with `B₀ ((L+1)|Z| + L + 2Δ + 2) ≤ |P| - 1` vanishes identically. -/
theorem motion_eq_zero_of_few_nonzero {L t Δ B₀ : ℕ} (hB₀ : ThmBound L t Δ B₀)
    (hB₀pos : 0 < B₀) {P : Finset Pt} {Del : SimpleGraph Pt} (hadm : Admissible L t Δ P Del)
    {w : Pt → Pt} (hw : IsMotion P w) {Z : Finset Pt} (hZ : ∀ p ∈ P, p ∉ Z → w p = 0)
    (hbig : B₀ * ((L + 1) * Z.card + L + 2 * Δ + 2) ≤ P.card - 1) :
    ∀ p ∈ P, w p = 0 := by
  classical
  intro p hp
  have hL := hadm.1
  obtain ⟨Hd, hHdsub, hHdvis, hHdcard⟩ := many_hidden_partners hB₀ hB₀pos hadm hp
  have hdiv : (L + 1) * Z.card + L + 2 * Δ + 2 ≤ (P.card - 1) / B₀ :=
    (Nat.le_div_iff_mul_le hB₀pos).2 (by rw [mul_comm]; exact hbig)
  -- a chosen blocker for each hidden partner
  have hblk : ∀ q ∈ Hd, ∃ s ∈ P, s ∈ openSegment ℝ p q := by
    intro q hq
    have := hHdvis q hq
    unfold Visible at this
    push Not at this
    exact this
  choose! s hsP hsseg using hblk
  -- partners lost to nonzero velocities of the partner or of its blocker
  set Good := Hd.filter (fun q => q ∉ Z ∧ s q ∉ Z) with hGood
  have hlost1 : (Hd.filter (fun q => q ∈ Z)).card ≤ Z.card :=
    Finset.card_le_card (fun q hq => (Finset.mem_filter.1 hq).2)
  have hlost2 : (Hd.filter (fun q => s q ∈ Z)).card ≤ L * Z.card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := s) (t := Z)
    · intro q hq
      exact (Finset.mem_filter.1 hq).2
    · intro b _
      set Fb := (Hd.filter (fun q => s q ∈ Z)).filter (fun q => s q = b) with hFb
      by_cases hne : Fb.Nonempty
      · obtain ⟨q₀, hq₀⟩ := hne
        have hq₀Hd : q₀ ∈ Hd := (Finset.mem_filter.1 (Finset.mem_filter.1 hq₀).1).1
        have hsq₀ : s q₀ = b := (Finset.mem_filter.1 hq₀).2
        have hbp : b ≠ p := by
          rw [← hsq₀]
          intro h
          have hq₀p : q₀ ≠ p := (Finset.mem_erase.1 (hHdsub hq₀Hd)).1
          have := hsseg q₀ hq₀Hd
          rw [h, left_mem_openSegment_iff] at this
          exact hq₀p this.symm
        have hpFb : p ∉ Fb := fun h =>
          (Finset.mem_erase.1 (hHdsub (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1)).1 rfl
        have hcol : Collinear ℝ ((insert p Fb : Finset Pt) : Set Pt) := by
          apply collinear_of_det2 (p := p) (v := b - p) (by simp) (sub_ne_zero.2 hbp)
          intro q hq
          rw [Finset.coe_insert, Set.mem_insert_iff] at hq
          rcases hq with rfl | hq
          · rw [sub_self]; unfold det2; simp
          · have hq' := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
            have hqHd := (Finset.mem_filter.1 hq'.1).1
            have h1 := det2_of_mem_openSegment (hsseg q hqHd)
            rw [hq'.2] at h1
            -- `det(q - p, b - p) = 0` gives `det(b - p, q - p) = 0`
            rw [det2_comm, h1, neg_zero]
        have hsub : insert p Fb ⊆ P := by
          refine Finset.insert_subset hp (fun q hq => ?_)
          exact Finset.mem_of_mem_erase
            (hHdsub (Finset.mem_filter.1 (Finset.mem_filter.1 hq).1).1)
        have := hL _ hsub hcol
        rw [Finset.card_insert_of_notMem hpFb] at this
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
        simp
  have hGoodcard : L + 1 ≤ Good.card := by
    have hsplit : Hd.card ≤ Good.card + (Hd.filter (fun q => q ∈ Z)).card +
        (Hd.filter (fun q => s q ∈ Z)).card := by
      have hsub : Hd ⊆ Good ∪ Hd.filter (fun q => q ∈ Z) ∪ Hd.filter (fun q => s q ∈ Z) := by
        intro q hq
        by_cases h1 : q ∈ Z
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hq, h1⟩))
        · by_cases h2 : s q ∈ Z
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hq, h2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.2 ⟨hq, h1, h2⟩))
      calc Hd.card ≤ (Good ∪ Hd.filter (fun q => q ∈ Z) ∪ Hd.filter (fun q => s q ∈ Z)).card :=
            Finset.card_le_card hsub
        _ ≤ (Good ∪ Hd.filter (fun q => q ∈ Z)).card + (Hd.filter (fun q => s q ∈ Z)).card :=
            Finset.card_union_le _ _
        _ ≤ Good.card + (Hd.filter (fun q => q ∈ Z)).card +
              (Hd.filter (fun q => s q ∈ Z)).card := by
            gcongr; exact Finset.card_union_le _ _
    have hmul : (L + 1) * Z.card = L * Z.card + Z.card := by ring
    omega
  -- each good partner forces `det(q - p, w p) = 0`
  have hkey : ∀ q ∈ Good, det2 (q - p) (w p) = 0 := by
    intro q hq
    obtain ⟨hqHd, hqZ, hsZ⟩ := Finset.mem_filter.1 hq
    have hqP : q ∈ P := Finset.mem_of_mem_erase (hHdsub hqHd)
    obtain ⟨θ, h0, h1, hs⟩ := mem_openSegment_iff'.1 (hsseg q hqHd)
    have hmot := hw p hp q hqP (s q) (hsP q hqHd) θ h0 h1 hs
    rw [hZ (s q) (hsP q hqHd) hsZ, hZ q hqP hqZ, smul_zero, sub_zero, zero_sub, det2_neg_right,
      det2_smul_right, neg_eq_zero] at hmot
    exact (mul_eq_zero.1 hmot).resolve_left (by linarith)
  -- the good partners are not all on one line through `p`
  by_contra hwp
  by_cases hpar : ∀ q ∈ Good, ∀ q' ∈ Good, det2 (q - p) (q' - p) = 0
  · obtain ⟨q₀, hq₀⟩ : Good.Nonempty := Finset.card_pos.1 (by omega)
    have hq₀Hd := (Finset.mem_filter.1 hq₀).1
    have hq₀p : q₀ ≠ p := (Finset.mem_erase.1 (hHdsub hq₀Hd)).1
    have hpGood : p ∉ Good := fun h =>
      (Finset.mem_erase.1 (hHdsub (Finset.mem_filter.1 h).1)).1 rfl
    have hcol : Collinear ℝ ((insert p Good : Finset Pt) : Set Pt) := by
      apply collinear_of_det2 (p := p) (v := q₀ - p) (by simp) (sub_ne_zero.2 hq₀p)
      intro q hq
      rw [Finset.coe_insert, Set.mem_insert_iff] at hq
      rcases hq with rfl | hq
      · rw [sub_self]; unfold det2; simp
      · exact hpar q₀ hq₀ q hq
    have hsub : insert p Good ⊆ P := Finset.insert_subset hp (fun q hq =>
      Finset.mem_of_mem_erase (hHdsub (Finset.mem_filter.1 hq).1))
    have := hL _ hsub hcol
    rw [Finset.card_insert_of_notMem hpGood] at this
    omega
  · push Not at hpar
    obtain ⟨q, hq, q', hq', hdet⟩ := hpar
    exact hwp (eq_zero_of_det2 hdet (hkey q hq) (hkey q' hq'))

end BLBC
