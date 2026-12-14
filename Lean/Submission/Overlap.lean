import BLBC.Lemma22.Windows

/-! # Page 6, Lemma 3.3. The sharp window overlap at a tie. -/
namespace BLBC.Submission
open Classical Finset
variable {P : Finset Pt} {s t x : ℝ} {L m j : ℕ}

/-- At one boundary, every outgoing label tied with every incoming
label. They are all on the same line. Equal counts on the two sides
bound the loss by half the maximum number on a line. -/
theorem boundary_loss (hL : LineBound P L) (h : j ≤ P.card)
    (hst : s ≤ t) (hx : ∀ e ∈ events P, s < e → e ≤ t → e = x) :
    2 * (win P s j 0 \ win P t j 0).card ≤ L ∧
    2 * (win P t j 0 \ win P s j 0).card ≤ L := by
  let A := win P s j 0
  let B := win P t j 0
  have hA : A.card = j := card_win (by omega)
  have hB : B.card = j := card_win (by omega)
  have eq : (A \ B).card = (B \ A).card := by
    have h₁ := card_sdiff_add_card_inter A B
    have h₂ := card_sdiff_add_card_inter B A
    rw [inter_comm] at h₂
    omega
  change 2 * (A \ B).card ≤ L ∧ 2 * (B \ A).card ≤ L
  rw [← eq, and_self]
  rcases (A \ B).eq_empty_or_nonempty with he|⟨a,ha⟩
  · simp [he]
  have hn : 0 < (B \ A).card := eq ▸ card_pos.mpr ⟨a,ha⟩
  obtain ⟨b,hb⟩ := card_pos.mp hn
  have tied (p) (hp : p ∈ A \ B) (q) (hq : q ∈ B \ A) : det2 (x,-1) (p-q) = 0 := by
    simp only [A,B,mem_sdiff,win,mem_filter,zero_le,true_and,zero_add] at hp hq
    have h₁ : rank P s p < rank P s q := hp.1.2.trans_le (le_of_not_gt (fun e => hq.2 ⟨hq.1.1,e⟩))
    have h₂ : rank P t q < rank P t p := hq.1.2.trans_le (le_of_not_gt (fun e => hp.2 ⟨hp.1.1,e⟩))
    have h₃ := (rank_le_iff (s := s) hq.1.1 hp.1.1).not.mp h₁.not_ge
    have h₄ := (rank_le_iff (s := t) hq.1.1 hp.1.1).mp h₂.le
    obtain ⟨hne, h₅, h₆⟩ := flip_ev (p := p) (q := q) hst
      (fun e => (not_lt_of_ge h₄) (e.mp (lt_of_not_ge h₃)))
    exact det2_line hne (hx _ (ev_mem_events hp.1.1 hq.1.1 hne) h₅ h₆)
  have hsub : (A \ B) ∪ (B \ A) ⊆ P.filter (fun p => det2 (x,-1) (p-b) = 0) := by
    intro p hp
    rcases mem_union.mp hp with ha'|hb'
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp ha').1).1, tied p ha' b hb⟩
    · refine mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hb').1).1, ?_⟩
      have e₁ := tied a ha b hb
      have e₂ := tied a ha p hb'
      simp only [det2,Prod.fst_sub,Prod.snd_sub] at *
      linarith
  have hc := (card_le_card hsub).trans
    (card_on_line_le hL (Finset.Subset.refl P) (a := b) (u := (x,-1)) (by simp [Prod.ext_iff]))
  have hd : Disjoint (A \ B) (B \ A) := disjoint_left.mpr
    (fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1)
  rw [card_union_of_disjoint hd, ← eq] at hc
  omega

/-- The two boundary losses together are at most L. -/
theorem overlap (hL : LineBound P L) (h : j+m ≤ P.card)
    (hst : s ≤ t) (hx : ∀ e ∈ events P, s < e → e ≤ t → e = x) :
    m-L ≤ (win P s m j ∩ win P t m j).card := by
  have hs : win P s m j \ win P t m j ⊆
      (win P t j 0 \ win P s j 0) ∪ (win P s (j+m) 0 \ win P t (j+m) 0) := by
    intro p hp
    simp only [win, mem_sdiff, mem_filter, zero_le, true_and, zero_add, mem_union] at hp ⊢
    simp only [hp.1.1, true_and] at hp ⊢
    omega
  have hi := (boundary_loss hL h hst hx).1
  have lo := (boundary_loss hL (show j ≤ P.card by omega) hst hx).2
  have he := (card_le_card hs).trans (card_union_le _ _)
  have hc := card_sdiff_add_card_inter (win P s m j) (win P t m j)
  rw [card_win h] at hc
  omega

end BLBC.Submission
