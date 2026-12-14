import BLBC.Section4.Coordinates

/-!
# Resolving the sweep into distinct crossings

The lexicographic score is the intercept followed by two tie breakers.
They are the coefficients obtained by perturbing the ordinates by
ε X² + ε² X³. The original slopes and incidence labels are retained.
-/
namespace BLBC.Sweep
open Classical Finset
noncomputable section

abbrev Time := ℝ ×ₗ ℝ ×ₗ ℝ

def event (P : Finset Pt) (p : Pt × Pt) : Time :=
  let u := X P p.1
  let v := X P p.2
  toLex (slope P p.1 p.2, toLex (u + v, u^2 + u*v + v^2))

def score (P : Finset Pt) (t : Time) (i : Pt) : Time :=
  let x := X P i
  toLex (intercept P (ofLex t).1 i,
    toLex (x^2 - (ofLex (ofLex t).2).1 * x, x^3 - (ofLex (ofLex t).2).2 * x))

variable {P : Finset Pt} {i j k : Pt} {t : Time}

private lemma secant {x y a b c : ℝ} (h : x < y) (e : b - a = (y-x)*c) :
    a < b ↔ 0 < c := by
  rw [← sub_pos, e, mul_pos_iff_of_pos_left (sub_pos.mpr h)]

lemma score_lt (h : X P i < X P j) :
    score P t i < score P t j ↔ t < event P (i,j) := by
  induction t using Lex.rec with | _ t =>
  obtain ⟨a,t⟩ := t
  induction t using Lex.rec with | _ t =>
  obtain ⟨b,c⟩ := t
  -- Show all three comparisons as inequalities between divided differences.
  have h₁ : intercept P a i < intercept P a j ↔ a < slope P i j := by
    rw [slope, lt_div_iff₀ (sub_pos.mpr h)]
    unfold intercept
    constructor <;> intro e <;> linarith
  have h₂ : X P i ^ 2 - b * X P i < X P j ^ 2 - b * X P j ↔ b < X P i + X P j := by
    rw [secant h (c := X P i + X P j - b) (by ring), sub_pos]
  have h₂' : X P i ^ 2 - b * X P i = X P j ^ 2 - b * X P j ↔ b = X P i + X P j := by
    rw [← sub_eq_zero, show X P i ^ 2 - b * X P i - (X P j ^ 2 - b * X P j) =
      (X P j - X P i) * (b - (X P i + X P j)) by ring,
      mul_eq_zero, or_iff_right (sub_ne_zero.mpr h.ne'), sub_eq_zero]
  have h₃ : X P i ^ 3 - c * X P i < X P j ^ 3 - c * X P j ↔
      c < X P i ^ 2 + X P i * X P j + X P j ^ 2 := by
    rw [secant h (c := X P i ^ 2 + X P i * X P j + X P j ^ 2 - c) (by ring), sub_pos]
  simp only [score, event, Prod.Lex.toLex_lt_toLex, ofLex_toLex, h₁, h₂, h₂', h₃,
    show intercept P a i = intercept P a j ↔ a = slope P i j by
      rw [eq_comm, intercept_eq_iff h, eq_comm]]

lemma score_eq (h : X P i < X P j) :
    score P t i = score P t j ↔ t = event P (i,j) := by
  induction t using Lex.rec with | _ t =>
  obtain ⟨a,t⟩ := t
  induction t using Lex.rec with | _ t =>
  obtain ⟨b,c⟩ := t
  have h₂ : X P i ^ 2 - b * X P i = X P j ^ 2 - b * X P j ↔ b = X P i + X P j := by
    rw [← sub_eq_zero, show X P i ^ 2 - b * X P i - (X P j ^ 2 - b * X P j) =
      (X P j - X P i) * (b - (X P i + X P j)) by ring,
      mul_eq_zero, or_iff_right (sub_ne_zero.mpr h.ne'), sub_eq_zero]
  have h₃ : X P i ^ 3 - c * X P i = X P j ^ 3 - c * X P j ↔
      c = X P i ^ 2 + X P i * X P j + X P j ^ 2 := by
    rw [← sub_eq_zero, show X P i ^ 3 - c * X P i - (X P j ^ 3 - c * X P j) =
      (X P j - X P i) * (c - (X P i ^ 2 + X P i * X P j + X P j ^ 2)) by ring,
      mul_eq_zero, or_iff_right (sub_ne_zero.mpr h.ne'), sub_eq_zero]
  simp only [score, event, Equiv.apply_eq_iff_eq, Prod.mk.injEq, ofLex_toLex, h₂, h₃,
    show intercept P a i = intercept P a j ↔ a = slope P i j by
      rw [eq_comm, intercept_eq_iff h, eq_comm]]

lemma score_gt (h : X P i < X P j) :
    score P t j < score P t i ↔ event P (i,j) < t := by
  rw [← not_le, le_iff_lt_or_eq, score_lt h, score_eq h, ← le_iff_lt_or_eq, not_le]

lemma event_inj : Set.InjOn (event P) ↑(pairs P) := by
  rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl e
  obtain ⟨hi,hj,ha⟩ := mem_pairs.mp hij
  obtain ⟨hk,hl,hb⟩ := mem_pairs.mp hkl
  simp only [event, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at e
  obtain ⟨-,hs,he⟩ := e
  have hd : X P j - X P i = X P l - X P k := by
    have hd' : (X P j - X P i)^2 = (X P l - X P k)^2 := by
      linear_combination 4 * he - 3 * (X P i + X P j + (X P k + X P l)) * hs
    nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]
  exact Prod.ext (X_inj hi hk (by linarith)) (X_inj hj hl (by linarith))

/-- Fractional prefixes allow the horizontal coordinate to fall inside an edge. -/
def Box (P : Finset Pt) (c : Pt → ℝ) : Prop := ∀ i ∈ P, 0 ≤ c i ∧ c i ≤ 1

def Greedy {α : Type} [LinearOrder α] (P : Finset Pt) (key : Pt → α) (c : Pt → ℝ) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, key i < key j → 0 < c j → c i = 1

lemma greedy_exists {α : Type} [LinearOrder α] (key : Pt → α) (P : Finset Pt) (u : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ P.card) :
    ∃ c, Box P c ∧ (∑ i ∈ P, c i) = u ∧ Greedy P key c := by
  induction P using Finset.strongInductionOn generalizing u with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with rfl | hP
    · simp at hu'
      exact ⟨fun _ => 0, by simp [Box], by simp [le_antisymm hu hu'], by simp [Greedy]⟩
    obtain ⟨i,hi,hmin⟩ := P.exists_min_image key hP
    have hc : ((P.erase i).card : ℝ) + 1 = P.card := by exact_mod_cast card_erase_add_one hi
    obtain ⟨c,hbox,hs,hg⟩ := ih (P.erase i) (erase_ssubset hi) (u - min 1 u)
      (sub_nonneg.mpr (min_le_right _ _)) (by
        rcases le_total 1 u with h|h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h, sub_self]; positivity)
    let d := fun j => if j = i then min 1 u else c j
    have hd : ∀ j ∈ P.erase i, d j = c j :=
      fun j hj => ite_eq_right (mem_erase.mp hj).1
    refine ⟨d, ?_, ?_, ?_⟩
    · intro j hj
      by_cases e : j = i
      · simp [d, e, hu]
      · rw [hd j (mem_erase.mpr ⟨e,hj⟩)]
        exact hbox _ (mem_erase.mpr ⟨e,hj⟩)
    · rw [← add_sum_erase _ d hi, sum_congr rfl hd, hs]
      simp [d]
    · intro j hj k hk hjk hdpos
      have hki : k ≠ i := by rintro rfl; exact (hmin j hj).not_gt hjk
      have hke := mem_erase.mpr ⟨hki,hk⟩
      rw [hd k hke] at hdpos
      by_cases e : j = i
      · have hp := (single_le_sum (f := c) (fun x hx => (hbox x hx).1) hke)
        have hm : 1 ≤ u := by
          by_contra! hn
          rw [hs, min_eq_right hn.le] at hp
          linarith
        simp [d, e, min_eq_left hm]
      · have hje := mem_erase.mpr ⟨e,hj⟩
        rw [hd j hje]
        exact hg _ hje _ hke hjk hdpos


def height (P : Finset Pt) (c : Pt → ℝ) := ∑ i ∈ P, c i * R P i

def MovesRight (P : Finset Pt) (c d : Pt → ℝ) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, d i < c i → c j < d j → X P i < X P j

variable {c d : Pt → ℝ}

lemma moves_right {s : Time} (hc : Box P c) (hd : Box P d)
    (hcg : Greedy P (score P s) c) (hdg : Greedy P (score P t) d)
    (hst : s < t) : MovesRight P c d := by
  intro i hi j hj h₁ h₂
  rcases lt_trichotomy (X P i) (X P j) with h|h|h
  · exact h
  · cases X_inj hi hj h
    exact (h₁.not_ge h₂.le).elim
  · rcases lt_or_ge s (event P (j,i)) with hs|hs
    · have he := hcg j hj i hi ((score_lt h).mpr hs) ((hd _ hi).1.trans_lt h₁)
      exact (h₂.not_ge ((hd _ hj).2.trans he.ge)).elim
    · have he := hdg i hi j hj ((score_gt h).mpr (hs.trans_lt hst)) ((hc _ hj).1.trans_lt h₂)
      exact (h₁.not_ge ((hc _ hi).2.trans he.ge)).elim

lemma exists_gain (he : (∑ i ∈ P, c i) = ∑ i ∈ P, d i)
    (hi : i ∈ P) (h : d i < c i) : ∃ j ∈ P, c j < d j := by
  by_contra! hn
  exact he.symm.not_lt (sum_lt_sum hn ⟨i,hi,h⟩)

lemma MovesRight.pivot (hm : MovesRight P c d) (hi : i ∈ P) (h : d i < c i) :
    ∃ k ∈ P, d k < c k ∧ (∀ j ∈ P, d j < c j → R P j ≤ R P k) ∧
      ∀ j ∈ P, c j < d j → R P k < R P j := by
  obtain ⟨k,hk,hmax⟩ := (P.filter fun i => d i < c i).exists_max_image (R P)
    ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  obtain ⟨hk,hkc⟩ := mem_filter.mp hk
  exact ⟨k,hk,hkc,fun j hj hjc => hmax _ (mem_filter.mpr ⟨hj,hjc⟩),
    fun j hj hjc => R_strict hk (hm _ hk _ hj hkc hjc)⟩

lemma MovesRight.strict (hm : MovesRight P c d)
    (he : (∑ i ∈ P, c i) = ∑ i ∈ P, d i)
    (hi : i ∈ P) (h : d i < c i) : height P c < height P d := by
  obtain ⟨k,_,_,hl,hr⟩ := hm.pivot hi h
  obtain ⟨j,hj,hj'⟩ := exists_gain he hi h
  have hlt : 0 < ∑ i ∈ P, (d i - c i) * (R P i - R P k) := by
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

lemma MovesRight.le (hm : MovesRight P c d)
    (he : (∑ i ∈ P, c i) = ∑ i ∈ P, d i) : height P c ≤ height P d := by
  by_cases h : ∃ i ∈ P, d i < c i
  · obtain ⟨i,hi,h⟩ := h
    exact (hm.strict he hi h).le
  push Not at h
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h _ hi) (R_pos hi).le

lemma greedy_cross {α : Type} [LinearOrder α] {key : Pt → α}
    (hc : Box P c) (hd : Box P d) (hcg : Greedy P key c) (hdg : Greedy P key d)
    (he : (∑ i ∈ P, c i) = ∑ i ∈ P, d i)
    (hi : i ∈ P) (hj : j ∈ P) (hij : key i < key j) (hp : 0 < d j) : c i = 1 := by
  by_contra hn
  have ht := (hc i hi).2.lt_of_ne hn
  have hg := hdg i hi j hj hij hp
  obtain ⟨k,hk,hk'⟩ := exists_gain he.symm hi (ht.trans_eq hg.symm)
  rcases lt_or_ge (key i) (key k) with h|h
  · exact hn (hcg i hi k hk h ((hd k hk).1.trans_lt hk'))
  · have hh := hdg k hk j hj (h.trans_lt hij) hp
    exact hk'.not_ge ((hc k hk).2.trans hh.ge)

lemma greedy_middle (hc : Box P c) (hd : Box P d)
    (hcg : Greedy P (score P t) c) (hdg : Greedy P (score P t) d)
    (he : (∑ i ∈ P, c i) = ∑ i ∈ P, d i)
    {v : ℝ} (h₁ : height P c ≤ v) (h₂ : v ≤ height P d) :
    ∃ b, Box P b ∧ Greedy P (score P t) b ∧
      (∑ i ∈ P, b i) = ∑ i ∈ P, c i ∧ height P b = v := by
  rcases h₁.eq_or_lt with h|h
  · exact ⟨_,hc,hcg,rfl,h⟩
  let w := (v - height P c) / (height P d - height P c)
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
  · have heq : w * (height P d - height P c) = v - height P c :=
      div_mul_cancel₀ _ hpos.ne'
    simp only [height, add_mul, mul_assoc, sum_add_distrib, ← mul_sum] at heq ⊢
    linarith


def times (P : Finset Pt) := (pairs P).image (event P)

lemma mem_times (hi : i ∈ P) (hj : j ∈ P) (h : X P i < X P j) :
    event P (i,j) ∈ times P := mem_image_of_mem _ (mem_pairs.mpr ⟨hi,hj,h⟩)

lemma times_nonempty (hn : 2 ≤ P.card) : (times P).Nonempty := by
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hn
  rcases lt_trichotomy (X P i) (X P j) with h|h|h
  · exact ⟨_,mem_times hi hj h⟩
  · exact (hne (X_inj hi hj h)).elim
  · exact ⟨_,mem_times hj hi h⟩

lemma mass_bounds (hc : Box P c) :
    0 ≤ (∑ i ∈ P, c i) ∧ (∑ i ∈ P, c i) ≤ P.card := by
  refine ⟨sum_nonneg fun i hi => (hc i hi).1, ?_⟩
  simpa using sum_le_sum (s := P) (f := c) (g := fun _ => (1:ℝ)) fun i hi => (hc i hi).2

/-- Every point of the Minkowski sum occurs as a prefix at some sweep time. At fixed horizontal
coordinate take the first event where the path can reach the target height. -/
theorem covered (hn : 2 ≤ P.card) (hc : Box P c) :
    ∃ t ∈ times P, ∃ d, Box P d ∧ Greedy P (score P t) d ∧
      (∑ i ∈ P, d i) = ∑ i ∈ P, c i ∧ height P d = height P c := by
  let u := ∑ i ∈ P, c i
  obtain ⟨hu,hu'⟩ := mass_bounds hc
  let A := (times P).filter fun t => ∃ d, Box P d ∧ Greedy P (score P t) d ∧
    (∑ i ∈ P, d i) = u ∧ height P c ≤ height P d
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
    refine ⟨t,mem_filter.mpr ⟨ht,d,hd,?_,he,hm.le he.symm⟩⟩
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
  have hlo : height P b ≤ height P c := by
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
      exact hgt.not_ge (hm.le hbe)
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
  obtain ⟨f,hf,hfg,hfe,hfh⟩ := greedy_middle hb hd hbt hdg (hbe.trans he.symm) hlo hh
  exact ⟨t,ht,f,hf,hfg,hfe.trans hbe,hfh⟩

end
end BLBC.Sweep
