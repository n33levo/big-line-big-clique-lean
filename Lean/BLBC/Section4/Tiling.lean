import BLBC.Section4.Sweep

/-!
# The closed zonogon tiling

Points on a tile are specified by coefficients in the unit cube. The two
exchanging coefficients are free. All other coefficients are uniquely set
by the strict prefix at the exchange. This also specifies the weighted
prefix at shared edges without recourse to a choice of triangulation.
-/
namespace BLBC.Sweep
open Classical Finset
noncomputable section

variable {P : Finset Pt} {i j k : Pt} {t : Time} {c d : Pt → ℝ}

/-- Full coefficients below the cut, zero coefficients above it. -/
def Cut (P : Finset Pt) (t : Time) (i : Pt) (c : Pt → ℝ) : Prop :=
  ∀ k ∈ P, (score P t k < score P t i → c k = 1) ∧
           (score P t i < score P t k → c k = 0)

def OnTile (P : Finset Pt) (i j : Pt) (c : Pt → ℝ) : Prop :=
  (i,j) ∈ pairs P ∧ Box P c ∧ Cut P (event P (i,j)) i c

def zonogon (P : Finset Pt) : Set Pt := {p | ∃ c, Box P c ∧ massPoint P c = p}
def tile (P : Finset Pt) (i j : Pt) : Set Pt := {p | ∃ c, OnTile P i j c ∧ massPoint P c = p}

lemma Cut.greedy (h : Cut P t i c) : Greedy P (score P t) c := by
  intro j hj k hk hjk hp
  rcases lt_or_ge (score P t i) (score P t k) with hs|hs
  · exact (hp.ne' ((h k hk).2 hs)).elim
  exact (h j hj).1 (hjk.trans_le hs)

lemma cut_exists (hP : P.Nonempty) (hc : Box P c) (hg : Greedy P (score P t) c) :
    ∃ i ∈ P, Cut P t i c := by
  by_cases h : (P.filter fun k => c k < 1).Nonempty
  · obtain ⟨i,hi,hmin⟩ := exists_min_image _ (score P t) h
    obtain ⟨hi,hic⟩ := mem_filter.mp hi
    refine ⟨i,hi,fun k hk => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
    · by_contra hn
      exact (hmin k (mem_filter.mpr ⟨hk,(hc _ hk).2.lt_of_ne hn⟩)).not_gt hlt
    · exact le_antisymm (le_of_not_gt fun hp => hic.ne (hg i hi k hk hlt hp)) (hc _ hk).1
  · obtain ⟨i,hi,hmax⟩ := P.exists_max_image (score P t) hP
    refine ⟨i,hi,fun k hk => ⟨fun _ => ?_, fun hlt => ((hmax k hk).not_gt hlt).elim⟩⟩
    exact le_antisymm (hc _ hk).2 (le_of_not_gt fun hlt => h ⟨_,mem_filter.mpr ⟨hk,hlt⟩⟩)

/-- Nearest event in the order, including the current instant if possible. -/
private lemma nearest (T : Finset Time) (hT : T.Nonempty) (t : Time) :
    ∃ s ∈ T, ∀ z ∈ T, (z < s → z < t) ∧ (s < z → t < z) := by
  by_cases h : (T.filter fun s => t ≤ s).Nonempty
  · obtain ⟨s,hs,hmin⟩ := exists_min_image _ id h
    obtain ⟨hs,hts⟩ := mem_filter.mp hs
    exact ⟨s,hs,fun z hz => ⟨fun hlt => lt_of_not_ge fun hge =>
      (hmin z (mem_filter.mpr ⟨hz,hge⟩)).not_gt hlt,fun hlt => hts.trans_lt hlt⟩⟩
  · obtain ⟨s,hs,hmax⟩ := T.exists_max_image id hT
    exact ⟨s,hs,fun z hz => ⟨fun _ => lt_of_not_ge fun hge =>
      h ⟨_,mem_filter.mpr ⟨hz,hge⟩⟩,fun hlt => ((hmax z hz).not_gt hlt).elim⟩⟩

lemma Cut.to_tile (hn : 2 ≤ P.card) (hi : i ∈ P) (hc : Box P c) (h : Cut P t i c) :
    ∃ j k, OnTile P j k c := by
  let A := (pairs P).filter fun p => p.1 = i ∨ p.2 = i
  have hA : A.Nonempty := by
    have hp : (P.erase i).Nonempty := card_pos.mp (by
      have := card_erase_add_one hi
      omega)
    obtain ⟨k,hk⟩ := hp
    obtain ⟨hne,hk⟩ := mem_erase.mp hk
    rcases lt_trichotomy (X P i) (X P k) with e|e|e
    · exact ⟨(i,k),mem_filter.mpr ⟨mem_pairs.mpr ⟨hi,hk,e⟩, .inl rfl⟩⟩
    · exact (hne (X_inj hi hk e).symm).elim
    · exact ⟨(k,i),mem_filter.mpr ⟨mem_pairs.mpr ⟨hk,hi,e⟩, .inr rfl⟩⟩
  obtain ⟨s,hs,hnr⟩ := nearest (A.image (event P)) (hA.image _) t
  have hcs : Cut P s i c := by
    intro k hk
    rcases lt_trichotomy (X P i) (X P k) with e|e|e
    · have hz := hnr _ (mem_image_of_mem (event P)
        (show (i,k) ∈ A from mem_filter.mpr ⟨mem_pairs.mpr ⟨hi,hk,e⟩, .inl rfl⟩))
      exact ⟨fun h' => (h k hk).1 ((score_gt e).mpr (hz.1 ((score_gt e).mp h'))),
        fun h' => (h k hk).2 ((score_lt e).mpr (hz.2 ((score_lt e).mp h')))⟩
    · cases X_inj hi hk e
      simp
    · have hz := hnr _ (mem_image_of_mem (event P)
        (show (k,i) ∈ A from mem_filter.mpr ⟨mem_pairs.mpr ⟨hk,hi,e⟩, .inr rfl⟩))
      exact ⟨fun h' => (h k hk).1 ((score_lt e).mpr (hz.2 ((score_lt e).mp h'))),
        fun h' => (h k hk).2 ((score_gt e).mpr (hz.1 ((score_gt e).mp h')))⟩
  obtain ⟨⟨j,k⟩,hp,rfl⟩ := mem_image.mp hs
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  refine ⟨j,k,hp,hc,?_⟩
  have hs : score P (event P (j,k)) j = score P (event P (j,k)) i := by
    rcases he with e|e
    · exact congrArg _ e
    · exact ((score_eq (mem_pairs.mp hp).2.2).mpr rfl).trans (congrArg _ e)
  unfold Cut
  rw [hs]
  exact hcs

theorem tiling (hn : 2 ≤ P.card) (p : Pt) :
    p ∈ zonogon P ↔ ∃ i j, p ∈ tile P i j := by
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨t,_,d,hd,hg,he,hh⟩ := covered hn hc
    obtain ⟨i,hi,hcut⟩ := cut_exists (card_pos.mp (by omega)) hd hg
    obtain ⟨j,k,hjk⟩ := hcut.to_tile hn hi hd
    refine ⟨j,k,d,hjk,?_⟩
    unfold massPoint
    unfold height at hh
    rw [he,hh]
  · rintro ⟨i,j,c,hc,rfl⟩
    exact ⟨_,hc.2.1,rfl⟩

lemma OnTile.fixed (h : OnTile P i j c) (hk : k ∈ P) (hki : k ≠ i) (hkj : k ≠ j) :
    c k = if score P (event P (i,j)) k < score P (event P (i,j)) i then 1 else 0 := by
  obtain ⟨hi,_,_⟩ := mem_pairs.mp h.1
  split
  · exact (h.2.2 k hk).1 ‹_›
  · apply (h.2.2 k hk).2
    refine (le_of_not_gt ‹_›).lt_of_ne ?_
    intro heq
    rcases lt_trichotomy (X P i) (X P k) with hx|hx|hx
    · have e := event_inj h.1 (mem_pairs.mpr ⟨hi,hk,hx⟩) ((score_eq hx).mp heq)
      exact hkj (congrArg Prod.snd e).symm
    · exact hki (X_inj hi hk hx).symm
    · have e := event_inj h.1 (mem_pairs.mpr ⟨hk,hi,hx⟩) ((score_eq hx).mp heq.symm)
      exact hki (congrArg Prod.fst e).symm

/-- The points on a tile are exactly the translates of a closed unit square
in its two free coordinates. -/
def coeff (P : Finset Pt) (i j : Pt) (a b : ℝ) (k : Pt) : ℝ :=
  if k = i then a else if k = j then b else
    if score P (event P (i,j)) k < score P (event P (i,j)) i then 1 else 0

lemma coeff_tile (h : (i,j) ∈ pairs P) {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) : OnTile P i j (coeff P i j a b) := by
  have e := (score_eq (t := event P (i,j)) (mem_pairs.mp h).2.2).mpr rfl
  refine ⟨h,fun k _ => ?_,fun k _ => ?_⟩
  · unfold coeff
    split_ifs <;> first | exact ha | exact hb | norm_num
  · by_cases hi : k = i
    · simp [hi]
    by_cases hj : k = j
    · simp [hj,e]
    constructor
    · intro hlt
      simp [coeff,hi,hj,hlt]
    · intro hlt
      simp [coeff,hi,hj,hlt.not_gt]

lemma OnTile.coeff_eq (h : OnTile P i j c) (hk : k ∈ P) :
    c k = coeff P i j (c i) (c j) k := by
  by_cases hi : k = i
  · simp [coeff,hi]
  by_cases hj : k = j
  · subst k; simp [coeff,hi]
  · simp only [coeff,ite_eq_right hi,ite_eq_right hj]
    exact h.fixed hk hi hj


lemma OnTile.diff (hc : OnTile P i j c) (hd : OnTile P i j d) (f : Pt → ℝ) :
    (∑ k ∈ P, c k * f k) - (∑ k ∈ P, d k * f k) =
      (c i - d i)*f i + (c j - d j)*f j := by
  obtain ⟨hi,hj,hij⟩ := mem_pairs.mp hc.1
  have hne : j ≠ i := fun h => hij.ne (congrArg (X P) h.symm)
  rw [← sum_sub_distrib, ← add_sum_erase _ _ hi,
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hne,hj⟩)]
  have hz : ∑ k ∈ (P.erase i).erase j, (c k * f k - d k * f k) = 0 := by
    apply sum_eq_zero
    intro k hk
    obtain ⟨hkj,hk⟩ := mem_erase.mp hk
    obtain ⟨hki,hk⟩ := mem_erase.mp hk
    rw [hc.fixed hk hki hkj,hd.fixed hk hki hkj,sub_self]
  rw [hz]
  ring

lemma OnTile.param (hc : OnTile P i j c) :
    massPoint P c = massPoint P (coeff P i j 0 0) +
      c i • ((1:ℝ) / P.card, R P i / P.card) + c j • ((1:ℝ) / P.card, R P j / P.card) := by
  have hd := coeff_tile hc.1 (a := 0) (b := 0) (by simp) (by simp)
  have hx := hc.diff hd (fun _ => 1)
  have hy := hc.diff hd (R P)
  have hi : coeff P i j 0 0 i = 0 := by simp [coeff]
  have hj : coeff P i j 0 0 j = 0 := by simp [coeff]
  simp only [hi,hj,sub_zero,mul_one] at hx hy
  ext <;> simp only [massPoint,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] <;> [linear_combination (1/(P.card:ℝ))*hx; linear_combination (1/(P.card:ℝ))*hy]

lemma mass_eq (hp : P.Nonempty) (e : massPoint P c = massPoint P d) :
    (∑ i ∈ P, c i) = ∑ i ∈ P, d i ∧ height P c = height P d := by
  have hn : (P.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hp).ne'
  simp only [massPoint, Prod.mk.injEq, div_left_inj₀ hn] at e
  exact e

lemma MovesRight.unique (hm : MovesRight P c d)
    (e : massPoint P c = massPoint P d) (hi : i ∈ P) : c i = d i := by
  obtain ⟨he,hh⟩ := mass_eq ⟨i,hi⟩ e
  rcases lt_trichotomy (d i) (c i) with h|h|h
  · exact (hh.not_lt (hm.strict he hi h)).elim
  · exact h.symm
  · obtain ⟨j,hj,hj'⟩ := exists_gain he.symm hi h
    exact (hh.not_lt (hm.strict he hj hj')).elim

/-- Shared edges and vertices have identical coefficients on every incident tile. -/
theorem OnTile.unique {l m : Pt} (hc : OnTile P i j c) (hd : OnTile P l m d)
    (e : massPoint P c = massPoint P d) (hk : k ∈ P) : c k = d k := by
  rcases lt_trichotomy (event P (i,j)) (event P (l,m)) with h|h|h
  · exact (moves_right hc.2.1 hd.2.1 hc.2.2.greedy hd.2.2.greedy h).unique e hk
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (event_inj hc.1 hd.1 h)
    obtain ⟨he,hh⟩ := mass_eq ⟨k,hk⟩ e
    have hx := hc.diff hd (fun _ => 1)
    have hy := hc.diff hd (R P)
    simp only [mul_one,he,sub_self] at hx
    unfold height at hh
    rw [hh,sub_self] at hy
    have hr := R_strict (mem_pairs.mp hc.1).1 (mem_pairs.mp hc.1).2.2
    have hi : c i = d i := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (c i - d i) * (R P j - R P i) = 0 by
        linear_combination hy - (R P j)*hx)).resolve_right (sub_ne_zero.mpr hr.ne')
    have hj : c j = d j := by linarith
    rw [hc.coeff_eq hk,hd.coeff_eq hk,hi,hj]
  · exact ((moves_right hd.2.1 hc.2.1 hd.2.2.greedy hc.2.2.greedy h).unique e.symm hk).symm

/-- A point with both tile coordinates strictly internal lies on no other tile. -/
theorem OnTile.exclusive {l m : Pt} (hc : OnTile P i j c) (hd : OnTile P l m d)
    (e : massPoint P c = massPoint P d) (hi : c i ∈ Set.Ioo (0:ℝ) 1)
    (hj : c j ∈ Set.Ioo (0:ℝ) 1) : (i,j) = (l,m) := by
  obtain ⟨hiP,hjP,hij⟩ := mem_pairs.mp hc.1
  rw [hc.unique hd e hiP] at hi
  rw [hc.unique hd e hjP] at hj
  apply event_inj hc.1 hd.1
  symm
  apply (score_eq hij).mp
  rcases lt_trichotomy (score P (event P (l,m)) i) (score P (event P (l,m)) j) with h|h|h
  · exact (hi.2.ne (hd.2.2.greedy i hiP j hjP h hj.1)).elim
  · exact h
  · exact (hj.2.ne (hd.2.2.greedy j hjP i hiP h hi.1)).elim

end
end BLBC.Sweep
