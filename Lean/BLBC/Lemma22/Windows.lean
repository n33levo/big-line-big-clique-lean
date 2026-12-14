import BLBC.Lemma22.Projective

/-!
# Windows of sheared lexicographic orders (Lemma 2.2, step 7)

The manuscript uses intervals of `m` consecutive points in *generic affine projection orders*,
rotating the projection direction through a half-turn.  We use instead, for each real `s`, the
lexicographic order of the sheared coordinates `sh s p = (p.1 + s p.2, p.2)`.  It is a strict
total order on the plane for every `s` (no genericity is needed).  Its windows of `m` consecutive
ranks are convex restrictions.  Two orders whose parameters `s ≤ s'` enclose at most one
*event slope* differ only on collinear blocks, so their windows at the same position overlap in at
least `m - 2L` points.
-/

namespace BLBC

open Classical

noncomputable section

/-- Sheared coordinates. -/
def sh (s : ℝ) (p : Pt) : Pt := (p.1 + s * p.2, p.2)

lemma sh_injective (s : ℝ) : Function.Injective (sh s) := by
  intro p q h
  simp only [sh, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h2] at h1
  exact Prod.ext (by linarith) h2

lemma sh_comb (s a b : ℝ) (x y : Pt) : sh s (a • x + b • y) = a • sh s x + b • sh s y := by
  ext
  · simp [sh]; ring
  · simp [sh]

/-- Rank of `p` in the `s`-order of `P`. -/
def rank (P : Finset Pt) (s : ℝ) (p : Pt) : ℕ :=
  (P.filter fun q => toLex (sh s q) < toLex (sh s p)).card

variable {P : Finset Pt} {s : ℝ}

lemma rank_lt_of_lt {p q : Pt} (hp : p ∈ P) (h : toLex (sh s p) < toLex (sh s q)) :
    rank P s p < rank P s q := by
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩
  · have hpq : p ∈ P.filter fun x => toLex (sh s x) < toLex (sh s q) := by simp [hp, h]
    have := hsub hpq
    simp at this

lemma rank_injOn {p q : Pt} (hp : p ∈ P) (hq : q ∈ P) (h : rank P s p = rank P s q) : p = q := by
  rcases lt_trichotomy (toLex (sh s p)) (toLex (sh s q)) with h' | h' | h'
  · exact absurd (rank_lt_of_lt hp h') (by omega)
  · exact sh_injective s (toLex.injective h')
  · exact absurd (rank_lt_of_lt hq h') (by omega)

lemma rank_le_iff {p q : Pt} (hp : p ∈ P) (hq : q ∈ P) :
    rank P s p ≤ rank P s q ↔ toLex (sh s p) ≤ toLex (sh s q) := by
  constructor
  · intro h
    by_contra h'
    rw [not_le] at h'
    have := rank_lt_of_lt hq h'
    omega
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (rank_lt_of_lt hp h).le
    · rw [sh_injective s (toLex.injective h)]

lemma rank_lt_card {p : Pt} (hp : p ∈ P) : rank P s p < P.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have : p ∈ P.filter fun q => toLex (sh s q) < toLex (sh s p) := by rw [h]; exact hp
  simp at this

lemma image_rank : P.image (rank P s) = Finset.range P.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (rank_lt_card hp)
  · rw [Finset.card_range, Finset.card_image_of_injOn fun p hp q hq h => rank_injOn hp hq h]

lemma exists_rank {a : ℕ} (ha : a < P.card) : ∃ p ∈ P, rank P s p = a := by
  have : a ∈ P.image (rank P s) := by rw [image_rank]; exact Finset.mem_range.2 ha
  simpa using this

lemma card_filter_rank (a b : ℕ) (hb : b ≤ P.card) :
    (P.filter fun p => a ≤ rank P s p ∧ rank P s p < b).card = b - a := by
  have himg : (P.filter fun p => a ≤ rank P s p ∧ rank P s p < b).image (rank P s) =
      Finset.Ico a b := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨p, ⟨-, h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨p, hp, rfl⟩ := exists_rank (s := s) (P := P) (a := i) (by omega)
      exact ⟨p, ⟨hp, h1, h2⟩, rfl⟩
  rw [← Nat.card_Ico a b, ← himg, Finset.card_image_of_injOn]
  intro p hp q hq h
  exact rank_injOn (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hq).1 h

/-- The window of ranks `[j, j + m)` in the `s`-order. -/
def win (P : Finset Pt) (s : ℝ) (m j : ℕ) : Finset Pt :=
  P.filter fun p => j ≤ rank P s p ∧ rank P s p < j + m

lemma card_win {m j : ℕ} (h : j + m ≤ P.card) : (win P s m j).card = m := by
  rw [win, card_filter_rank _ _ h]; omega

/-! ### Convexity of windows -/

lemma comb_lt {u x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hx : u < x)
    (hy : u ≤ y) : u < a * x + b * y := by
  have e : a * x + b * y - u = a * (x - u) + b * (y - u) := by linear_combination u * hab
  have h1 : 0 < a * (x - u) := mul_pos ha (by linarith)
  have h2 : 0 ≤ b * (y - u) := mul_nonneg hb.le (by linarith)
  linarith

lemma comb_le {u x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hx : u ≤ x)
    (hy : u ≤ y) : u ≤ a * x + b * y := by
  have e : a * x + b * y - u = a * (x - u) + b * (y - u) := by linear_combination u * hab
  have h1 : 0 ≤ a * (x - u) := mul_nonneg ha.le (by linarith)
  have h2 : 0 ≤ b * (y - u) := mul_nonneg hb.le (by linarith)
  linarith

lemma lex_le_comb {u x y : Pt} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : toLex u ≤ toLex x) (hy : toLex u ≤ toLex y) : toLex u ≤ toLex (a • x + b • y) := by
  rw [Prod.Lex.toLex_le_toLex] at hx hy ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rcases hx with hx | ⟨hx1, hx2⟩ <;> rcases hy with hy | ⟨hy1, hy2⟩
  · left; exact comb_lt ha hb hab hx hy.le
  · left; exact comb_lt ha hb hab hx hy1.le
  · left; rw [add_comm]; exact comb_lt hb ha (by linarith) hy hx1.le
  · right; constructor
    · rw [← hx1, ← hy1]; linear_combination (-u.1) * hab
    · exact comb_le ha hb hab hx2 hy2

lemma lex_comb_le {u x y : Pt} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : toLex x ≤ toLex u) (hy : toLex y ≤ toLex u) : toLex (a • x + b • y) ≤ toLex u := by
  rw [Prod.Lex.toLex_le_toLex] at hx hy ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rcases hx with hx | ⟨hx1, hx2⟩ <;> rcases hy with hy | ⟨hy1, hy2⟩
  · left; have := comb_lt ha hb hab (neg_lt_neg hx) (neg_le_neg hy.le); linarith
  · left; have := comb_lt ha hb hab (neg_lt_neg hx) (neg_le_neg hy1.le); linarith
  · left; have := comb_lt hb ha (by linarith) (neg_lt_neg hy) (neg_le_neg hx1.le); linarith
  · right; constructor
    · rw [hx1, hy1]; linear_combination u.1 * hab
    · have := comb_le ha hb hab (neg_le_neg hx2) (neg_le_neg hy2); linarith

lemma convex_shIcc (s : ℝ) (lo hi : Pt) :
    Convex ℝ {z : Pt | toLex (sh s lo) ≤ toLex (sh s z) ∧ toLex (sh s z) ≤ toLex (sh s hi)} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, sh_comb] at hx hy ⊢
  exact ⟨lex_le_comb ha hb hab hx.1 hy.1, lex_comb_le ha hb hab hx.2 hy.2⟩

theorem win_convexRestriction {m j : ℕ} (h : j + m ≤ P.card) (hm : 1 ≤ m) :
    ConvexRestriction P (win P s m j) := by
  obtain ⟨lo, hlo, hlo'⟩ := exists_rank (P := P) (s := s) (a := j) (by omega)
  obtain ⟨hi, hhi, hhi'⟩ := exists_rank (P := P) (s := s) (a := j + m - 1) (by omega)
  refine ⟨Finset.filter_subset _ _, _, convex_shIcc s lo hi, fun x hx => ?_⟩
  simp only [win, Finset.mem_filter, hx, true_and, Set.mem_ofPred_eq,
    ← rank_le_iff hlo hx, ← rank_le_iff hx hhi, hlo', hhi']
  omega

/-! ### Event slopes and order flips -/

/-- The parameter at which `p` and `q` tie in the sheared order. -/
def ev (p q : Pt) : ℝ := (p.1 - q.1) / (q.2 - p.2)

lemma ev_comm (p q : Pt) : ev p q = ev q p := by
  unfold ev; rw [← neg_div_neg_eq]; congr 1 <;> ring

lemma lt_iff_of_lt {p q : Pt} (hd : p.2 < q.2) :
    toLex (sh s p) < toLex (sh s q) ↔ ev p q ≤ s := by
  rw [Prod.Lex.toLex_lt_toLex, ev, div_le_iff₀ (by linarith)]
  simp only [sh]
  constructor
  · rintro (h | ⟨h, -⟩) <;> nlinarith
  · intro h
    rcases (show p.1 + s * p.2 ≤ q.1 + s * q.2 by nlinarith).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', hd⟩

lemma lt_iff_of_gt {p q : Pt} (hd : q.2 < p.2) :
    toLex (sh s p) < toLex (sh s q) ↔ s < ev p q := by
  rw [Prod.Lex.toLex_lt_toLex, ev, lt_div_iff_of_neg (by linarith)]
  simp only [sh]
  constructor
  · rintro (h | ⟨-, h⟩)
    · nlinarith
    · exact absurd h (by linarith)
  · intro h; left; nlinarith

lemma lt_iff_of_eq {p q : Pt} (hd : p.2 = q.2) :
    toLex (sh s p) < toLex (sh s q) ↔ p.1 < q.1 := by
  rw [Prod.Lex.toLex_lt_toLex]
  simp only [sh, hd]
  constructor
  · rintro (h | ⟨-, h⟩)
    · linarith
    · exact absurd h (lt_irrefl _)
  · intro h; left; linarith

/-- Two sheared orders `s ≤ s'` compare `p, q` differently only if their event slope lies in
`(s, s']`. -/
lemma flip_ev {p q : Pt} {s s' : ℝ} (hss : s ≤ s')
    (h : ¬ ((toLex (sh s p) < toLex (sh s q)) ↔ (toLex (sh s' p) < toLex (sh s' q)))) :
    p.2 ≠ q.2 ∧ s < ev p q ∧ ev p q ≤ s' := by
  rcases lt_trichotomy p.2 q.2 with hd | hd | hd
  · rw [lt_iff_of_lt hd, lt_iff_of_lt hd] at h
    refine ⟨hd.ne, ?_, ?_⟩
    · by_contra h'; rw [not_lt] at h'; exact h ⟨fun _ => h'.trans hss, fun _ => h'⟩
    · by_contra h'; rw [not_le] at h'
      exact h ⟨fun h2 => absurd (h2.trans hss) (not_le.2 h'), fun h2 => absurd h2 (not_le.2 h')⟩
  · rw [lt_iff_of_eq hd, lt_iff_of_eq hd] at h; exact absurd Iff.rfl h
  · rw [lt_iff_of_gt hd, lt_iff_of_gt hd] at h
    refine ⟨hd.ne', ?_, ?_⟩
    · by_contra h'; rw [not_lt] at h'
      exact h ⟨fun h2 => absurd h2 (not_lt.2 h'), fun h2 => absurd (lt_of_le_of_lt hss h2)
        (not_lt.2 h')⟩
    · by_contra h'; rw [not_le] at h'
      exact h ⟨fun _ => h', fun _ => lt_of_le_of_lt hss h' |> fun _ => by linarith⟩

/-- All event slopes of `P`. -/
def events (P : Finset Pt) : Finset ℝ :=
  ((P ×ˢ P).filter fun pq => pq.1.2 ≠ pq.2.2).image fun pq => ev pq.1 pq.2

lemma ev_mem_events {p q : Pt} (hp : p ∈ P) (hq : q ∈ P) (hne : p.2 ≠ q.2) :
    ev p q ∈ events P :=
  Finset.mem_image.2 ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hne⟩, rfl⟩

/-! ### Rank displacement and overlaps -/

lemma det2_line {x : ℝ} {p q : Pt} (hne : q.2 ≠ p.2) (h : ev q p = x) :
    det2 (x, -1) (q - p) = 0 := by
  unfold ev at h
  have hd : p.2 - q.2 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  rw [div_eq_iff hd] at h
  simp only [det2, Prod.fst_sub, Prod.snd_sub]
  linear_combination h

lemma rank_le_add {L : ℕ} (hL : LineBound P L) {p : Pt} (hp : p ∈ P) {s s' x : ℝ}
    (hss : s ≤ s') (hx : ∀ e ∈ events P, s < e → e ≤ s' → e = x) :
    rank P s p ≤ rank P s' p + L ∧ rank P s' p ≤ rank P s p + L := by
  have hFl := card_on_line_le hL (Finset.Subset.refl P) (a := p) (u := (x, -1))
    (by simp [Prod.ext_iff])
  set Fl := P.filter fun q => det2 (x, -1) (q - p) = 0
  have key : ∀ q ∈ P, ¬ ((toLex (sh s q) < toLex (sh s p)) ↔
      (toLex (sh s' q) < toLex (sh s' p))) → q ∈ Fl := by
    intro q hq hflip
    obtain ⟨hne, h1, h2⟩ := flip_ev hss hflip
    have := hx _ (ev_mem_events hq hp hne) h1 h2
    exact Finset.mem_filter.2 ⟨hq, det2_line hne this⟩
  constructor
  · calc rank P s p ≤ ((P.filter fun q => toLex (sh s' q) < toLex (sh s' p)) ∪ Fl).card := by
          apply Finset.card_le_card
          intro q hq
          rw [Finset.mem_filter] at hq
          by_cases h : toLex (sh s' q) < toLex (sh s' p)
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hq.1, h⟩)
          · exact Finset.mem_union_right _ (key q hq.1 fun hh => h (hh.1 hq.2))
      _ ≤ rank P s' p + Fl.card := Finset.card_union_le _ _
      _ ≤ rank P s' p + L := by omega
  · calc rank P s' p ≤ ((P.filter fun q => toLex (sh s q) < toLex (sh s p)) ∪ Fl).card := by
          apply Finset.card_le_card
          intro q hq
          rw [Finset.mem_filter] at hq
          by_cases h : toLex (sh s q) < toLex (sh s p)
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hq.1, h⟩)
          · exact Finset.mem_union_right _ (key q hq.1 fun hh => h (hh.2 hq.2))
      _ ≤ rank P s p + Fl.card := Finset.card_union_le _ _
      _ ≤ rank P s p + L := by omega

lemma card_inter_cross {L m j : ℕ} (hL : LineBound P L) (h : j + m ≤ P.card) (hm : 2 * L ≤ m)
    {s s' x : ℝ} (hss : s ≤ s') (hx : ∀ e ∈ events P, s < e → e ≤ s' → e = x) :
    m - 2 * L ≤ (win P s m j ∩ win P s' m j).card := by
  have hc := card_filter_rank (P := P) (s := s) (j + L) (j + m - L) (by omega)
  have hsub : (P.filter fun p => j + L ≤ rank P s p ∧ rank P s p < j + m - L) ⊆
      win P s m j ∩ win P s' m j := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hp, h1, h2⟩ := hp
    have hd := rank_le_add hL hp hss hx
    simp only [Finset.mem_inter, win, Finset.mem_filter]
    refine ⟨⟨hp, ?_, ?_⟩, ⟨hp, ?_, ?_⟩⟩ <;> omega
  have := Finset.card_le_card hsub
  omega

lemma card_inter_slide {m j : ℕ} (h : j + 1 + m ≤ P.card) :
    m - 1 ≤ (win P s m j ∩ win P s m (j + 1)).card := by
  have hc := card_filter_rank (P := P) (s := s) (j + 1) (j + m) (by omega)
  have hsub : (P.filter fun p => j + 1 ≤ rank P s p ∧ rank P s p < j + m) ⊆
      win P s m j ∩ win P s m (j + 1) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hp, h1, h2⟩ := hp
    simp only [Finset.mem_inter, win, Finset.mem_filter]
    refine ⟨⟨hp, ?_, ?_⟩, ⟨hp, ?_, ?_⟩⟩ <;> omega
  have := Finset.card_le_card hsub
  omega

/-! ### Connectivity -/

/-- **Connectivity of windows.**  A property of windows that holds for the first window of an
order below all events and propagates across overlaps of more than `3L` points holds for every
window of every sheared order. -/
theorem all_windows {L m : ℕ} (hL : LineBound P L) (hm : 5 * L + 2 ≤ m)
    (G : Finset Pt → Prop)
    (hG : ∀ s j s' j', j + m ≤ P.card → j' + m ≤ P.card → G (win P s m j) →
      3 * L < (win P s m j ∩ win P s' m j').card → G (win P s' m j'))
    (s₀ : ℝ) (hs₀ : ∀ e ∈ events P, s₀ < e) (h0 : G (win P s₀ m 0)) :
    ∀ s j, j + m ≤ P.card → G (win P s m j) := by
  -- sliding within one order
  have slide : ∀ s, G (win P s m 0) → ∀ j, j + m ≤ P.card → G (win P s m j) := by
    intro s hs j
    induction j with
    | zero => intro _; exact hs
    | succ j ih =>
      intro hj
      refine hG s j s (j + 1) (by omega) hj (ih (by omega)) ?_
      have := card_inter_slide (P := P) (s := s) (m := m) (j := j) (by omega)
      omega
  -- crossing between two orders separated by at most one event
  have cross : ∀ s s' x, s ≤ s' → (∀ e ∈ events P, s < e → e ≤ s' → e = x) →
      ((∀ j, j + m ≤ P.card → G (win P s m j)) ↔ (∀ j, j + m ≤ P.card → G (win P s' m j))) := by
    intro s s' x hss hx
    constructor
    · intro hs j hj
      refine hG s j s' j hj hj (hs j hj) ?_
      have := card_inter_cross hL hj (by omega) hss hx
      omega
    · intro hs j hj
      refine hG s' j s j hj hj (hs j hj) ?_
      have := card_inter_cross hL hj (by omega) hss hx
      rw [Finset.inter_comm] at this
      omega
  have base : ∀ j, j + m ≤ P.card → G (win P s₀ m j) := slide s₀ h0
  -- induction on the number of events `≤ s`
  suffices H : ∀ n, ∀ s, ((events P).filter (· ≤ s)).card = n →
      ∀ j, j + m ≤ P.card → G (win P s m j) from fun s => H _ s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn
    by_cases hne : ((events P).filter (· ≤ s)).Nonempty
    · set x := ((events P).filter (· ≤ s)).max' hne with hxdef
      have hxmem := Finset.max'_mem _ hne
      rw [← hxdef, Finset.mem_filter] at hxmem
      set F := (events P).filter (· < x)
      set s' : ℝ := if h : F.Nonempty then (x + F.max' h) / 2 else x - 1 with hs'
      have hs'x : s' < x := by
        rw [hs']; split_ifs with h
        · have := Finset.max'_mem F h
          rw [Finset.mem_filter] at this
          linarith [this.2]
        · linarith
      have honly : ∀ e ∈ events P, s' < e → e ≤ s → e = x := by
        intro e he h1 h2
        have hle : e ≤ x := Finset.le_max' _ _ (Finset.mem_filter.2 ⟨he, h2⟩)
        rcases hle.lt_or_eq with hlt | heq
        · exfalso
          have heF : e ∈ F := Finset.mem_filter.2 ⟨he, hlt⟩
          have hF : F.Nonempty := ⟨e, heF⟩
          have hle' := Finset.le_max' F e heF
          rw [hs', dite_eq_left_of_eq_true (eq_true hF)] at h1
          linarith
        · exact heq
      have hlt : ((events P).filter (· ≤ s')).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun e he => ?_, fun h => ?_⟩
        · rw [Finset.mem_filter] at he ⊢
          exact ⟨he.1, he.2.trans (hs'x.le.trans hxmem.2)⟩
        · have : x ∈ (events P).filter (· ≤ s') := by
            rw [h]; exact Finset.mem_filter.2 ⟨hxmem.1, hxmem.2⟩
          rw [Finset.mem_filter] at this
          linarith [this.2]
      have := ih _ hlt s' rfl
      exact (cross s' s x (hs'x.le.trans hxmem.2) honly).1 this
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hall : ∀ e ∈ events P, s < e := by
        intro e he
        by_contra h
        rw [not_lt] at h
        have : e ∈ (events P).filter (· ≤ s) := Finset.mem_filter.2 ⟨he, h⟩
        rw [hne] at this; simp at this
      rcases le_total s₀ s with h | h
      · exact (cross s₀ s 0 h fun e he _ h2 => absurd (hall e he) (not_lt.2 h2)).1 base
      · exact (cross s s₀ 0 h fun e he h1 h2 => absurd (hs₀ e he) (not_lt.2 h2)).2 base

/-! ### Every pair lies in a window -/

lemma win_of_between {L m : ℕ} {p q : Pt} (hp : p ∈ P) (hq : q ∈ P)
    (hlt : toLex (sh s p) < toLex (sh s q)) (Λ : Finset Pt) (hΛ : Λ.card ≤ L) (hqΛ : q ∈ Λ)
    (hbet : ∀ z ∈ P, toLex (sh s p) ≤ toLex (sh s z) → toLex (sh s z) < toLex (sh s q) → z ∈ Λ)
    (hLm : L ≤ m) (hmn : m ≤ P.card) :
    ∃ j, j + m ≤ P.card ∧ p ∈ win P s m j ∧ q ∈ win P s m j := by
  have hL1 : 1 ≤ L := lt_of_lt_of_le (Finset.card_pos.2 ⟨q, hqΛ⟩) hΛ
  have hgap : rank P s q ≤ rank P s p + (L - 1) := by
    calc rank P s q ≤ ((P.filter fun z => toLex (sh s z) < toLex (sh s p)) ∪ Λ.erase q).card := by
          apply Finset.card_le_card
          intro z hz
          rw [Finset.mem_filter] at hz
          by_cases h : toLex (sh s z) < toLex (sh s p)
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hz.1, h⟩)
          · refine Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, hbet z hz.1 (not_lt.1 h) hz.2⟩)
            rintro rfl; exact lt_irrefl _ hz.2
      _ ≤ rank P s p + (Λ.erase q).card := Finset.card_union_le _ _
      _ ≤ rank P s p + (L - 1) := by rw [Finset.card_erase_of_mem hqΛ]; omega
  have hpq := rank_lt_of_lt hp hlt
  have hpn := rank_lt_card (s := s) hp
  have hqn := rank_lt_card (s := s) hq
  refine ⟨min (rank P s p) (P.card - m), by omega, ?_, ?_⟩ <;>
    simp only [win, Finset.mem_filter, hp, hq, true_and] <;> omega

/-- **Every two points lie in a common window.** -/
theorem exists_win_pair {L m : ℕ} (hL : LineBound P L) (hLm : L ≤ m) (hm1 : 1 ≤ m)
    (hmn : m ≤ P.card)
    {p q : Pt} (hp : p ∈ P) (hq : q ∈ P) :
    ∃ s j, j + m ≤ P.card ∧ p ∈ win P s m j ∧ q ∈ win P s m j := by
  by_cases hpq : p = q
  · subst hpq
    have hpn := rank_lt_card (s := 0) hp
    refine ⟨0, min (rank P 0 p) (P.card - m), by omega, ?_, ?_⟩ <;>
      simp only [win, Finset.mem_filter, hp, true_and] <;> omega
  -- symmetric reduction to an ordered pair
  suffices H : ∀ s, ∀ p q, p ∈ P → q ∈ P → toLex (sh s p) < toLex (sh s q) →
      ∀ Λ : Finset Pt, Λ.card ≤ L → q ∈ Λ →
      (∀ z ∈ P, toLex (sh s p) ≤ toLex (sh s z) → toLex (sh s z) < toLex (sh s q) → z ∈ Λ) →
      ∃ j, j + m ≤ P.card ∧ p ∈ win P s m j ∧ q ∈ win P s m j by
    by_cases hy : p.2 = q.2
    · -- a horizontal pair: use an order beyond all events
      set sT : ℝ := if h : (events P).Nonempty then (events P).max' h else 0 with hsT
      have hT : ∀ e ∈ events P, e ≤ sT := by
        intro e he
        rw [hsT, dite_eq_left_of_eq_true (eq_true ⟨e, he⟩)]
        exact Finset.le_max' _ e he
      set Λ := P.filter fun z => det2 (1, 0) (z - p) = 0
      have hΛ : Λ.card ≤ L := card_on_line_le hL (Finset.Subset.refl P) (by simp [Prod.ext_iff])
      have hmemΛ : ∀ z ∈ P, z.2 = p.2 → z ∈ Λ := by
        intro z hz hz2
        exact Finset.mem_filter.2 ⟨hz, by simp [det2, hz2]⟩
      have hbet : ∀ a b, a ∈ P → b ∈ P → a.2 = p.2 → b.2 = p.2 → ∀ z ∈ P,
          toLex (sh sT a) ≤ toLex (sh sT z) → toLex (sh sT z) < toLex (sh sT b) → z ∈ Λ := by
        intro a b ha hb ha2 hb2 z hz h1 h2
        apply hmemΛ z hz
        by_contra hz2
        rcases lt_or_gt_of_ne hz2 with hlt | hgt
        · -- `z` below the line: then `a < z` is impossible at `sT`
          rcases h1.lt_or_eq with h1 | h1
          · rw [lt_iff_of_gt (by rw [ha2]; exact hlt)] at h1
            have := hT _ (ev_mem_events ha hz (by rw [ha2]; exact hlt.ne'))
            linarith
          · have := sh_injective sT (toLex.injective h1); subst this; exact hz2 ha2
        · rw [lt_iff_of_gt (by rw [hb2]; exact hgt)] at h2
          have := hT _ (ev_mem_events hz hb (by rw [hb2]; exact hgt.ne'))
          linarith
      rcases lt_trichotomy (toLex (sh sT p)) (toLex (sh sT q)) with h | h | h
      · obtain ⟨j, hj⟩ := H sT p q hp hq h Λ hΛ (hmemΛ q hq hy.symm)
          (hbet p q hp hq rfl hy.symm)
        exact ⟨sT, j, hj⟩
      · exact absurd (sh_injective sT (toLex.injective h)) hpq
      · obtain ⟨j, hj1, hj2, hj3⟩ := H sT q p hq hp h Λ hΛ (hmemΛ p hp rfl)
          (hbet q p hq hp hy.symm rfl)
        exact ⟨sT, j, hj1, hj3, hj2⟩
    · -- a non-horizontal pair: use the order at its event slope
      set e := ev p q
      have htie : p.1 + e * p.2 = q.1 + e * q.2 := by
        have hd : q.2 - p.2 ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
        simp only [e, ev]
        field_simp
        ring
      set Λ := P.filter fun z => det2 (e, -1) (z - p) = 0
      have hΛ : Λ.card ≤ L := card_on_line_le hL (Finset.Subset.refl P) (by simp [Prod.ext_iff])
      have hmemΛ : ∀ z ∈ P, z.1 + e * z.2 = p.1 + e * p.2 → z ∈ Λ := by
        intro z hz h
        exact Finset.mem_filter.2 ⟨hz, by simp only [det2, Prod.fst_sub, Prod.snd_sub]; linarith⟩
      have hbet : ∀ a b, a ∈ P → b ∈ P → a.1 + e * a.2 = p.1 + e * p.2 →
          b.1 + e * b.2 = p.1 + e * p.2 → ∀ z ∈ P,
          toLex (sh e a) ≤ toLex (sh e z) → toLex (sh e z) < toLex (sh e b) → z ∈ Λ := by
        intro a b ha hb ha1 hb1 z hz h1 h2
        apply hmemΛ z hz
        rw [Prod.Lex.toLex_le_toLex] at h1
        rw [Prod.Lex.toLex_lt_toLex] at h2
        simp only [sh] at h1 h2
        rcases h1 with h1 | ⟨h1, -⟩ <;> rcases h2 with h2 | ⟨h2, -⟩ <;> linarith
      rcases lt_trichotomy (toLex (sh e p)) (toLex (sh e q)) with h | h | h
      · obtain ⟨j, hj⟩ := H e p q hp hq h Λ hΛ (hmemΛ q hq htie.symm)
          (hbet p q hp hq rfl htie.symm)
        exact ⟨e, j, hj⟩
      · exact absurd (sh_injective e (toLex.injective h)) hpq
      · obtain ⟨j, hj1, hj2, hj3⟩ := H e q p hq hp h Λ hΛ (hmemΛ p hp rfl)
          (hbet q p hq hp htie.symm rfl)
        exact ⟨e, j, hj1, hj3, hj2⟩
  intro s p q hp hq hlt Λ hΛ hqΛ hbet
  exact win_of_between hp hq hlt Λ hΛ hqΛ hbet hLm hmn

end

end BLBC
