import BLBC.Anchor
import BLBC.Lemma22.Windows
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Generic projections, rotation and the block argument of §§2 and 3. -/
namespace BLBC.Manuscript
open Classical
noncomputable section

def projection (θ : ℝ) (p : Pt) : ℝ := Real.cos θ * p.1 + Real.sin θ * p.2

theorem rotate (s : ℝ) (p q : Pt) :
    projection (Real.arctan s) p < projection (Real.arctan s) q ↔
    (sh s p).1 < (sh s q).1 := by
  have h := Real.cos_arctan_pos s
  have e (r : Pt) : projection (Real.arctan s) r =
      Real.cos (Real.arctan s) * (sh s r).1 := by
    have hs := Real.tan_arctan s
    rw [Real.tan_eq_sin_div_cos, div_eq_iff h.ne'] at hs
    simp only [projection, sh, hs]
    ring
  rw [e, e, mul_lt_mul_iff_right₀ h]

lemma generic_projection (P : Finset Pt) :
    ∃ s : ℝ, Set.InjOn (fun p => (sh s p).1) (P : Set Pt) := by
  obtain ⟨s, hs⟩ := (events P).finite_toSet.exists_notMem
  refine ⟨s, ?_⟩
  intro p hp q hq he
  change p.1 + s * p.2 = q.1 + s * q.2 at he
  by_cases h : p.2 = q.2
  · exact Prod.ext (by rw [h] at he; linarith) h
  have hev : ev p q = s := (div_eq_iff (sub_ne_zero.mpr (Ne.symm h))).mpr (by linarith)
  exact (hs (hev ▸ ev_mem_events hp hq h)).elim

lemma strip_split {P Q : Finset Pt} (hc : BlockerClosed P Q)
    {s : ℝ} (hg : Set.InjOn (fun p => (sh s p).1) (P : Set Pt))
    {m : ℕ} (hm : m ≤ Q.card) :
    ∃ D ⊆ Q, D.card = m ∧ BlockerClosed P D ∧ BlockerClosed P (Q \ D) := by
  let D := win Q s m 0
  have mem (p) (hp : p ∈ Q) : p ∈ D ↔ rank Q s p < m := by simp [D, win, hp]
  have le (p q : Pt) (hp : p ∈ Q) (hq : q ∈ Q) (h : (sh s p).1 ≤ (sh s q).1) :
      rank Q s p ≤ rank Q s q := by
    rcases h.lt_or_eq with h | h
    · exact (rank_lt_of_lt hp (Prod.Lex.left _ _ h)).le
    · rw [hg (hc.1 hp) (hc.1 hq) h]
  have between (p q r : Pt) (hp : p ∈ Q) (hq : q ∈ Q) (hr : r ∈ P)
      (h : r ∈ openSegment ℝ p q) :
      r ∈ Q ∧ ((rank Q s p ≤ rank Q s r ∧ rank Q s r ≤ rank Q s q) ∨
        (rank Q s q ≤ rank Q s r ∧ rank Q s r ≤ rank Q s p)) := by
    have hr' := hc.2 p hp q hq r hr h
    refine ⟨hr',?_⟩
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := h
    have e : (sh s (a • p + b • q)).1 = a * (sh s p).1 + b * (sh s q).1 := by
      rw [sh_comb]; rfl
    rcases le_total (sh s p).1 (sh s q).1 with h | h
    · exact Or.inl ⟨le _ _ hp hr' (by rw [e]; exact comb_le ha hb hab le_rfl h),
        le _ _ hr' hq (by rw [e]; linarith [mul_le_mul_of_nonneg_left h ha.le, congrArg (· * (sh s q).1) hab])⟩
    · exact Or.inr ⟨le _ _ hq hr' (by rw [e]; exact comb_le ha hb hab h le_rfl),
        le _ _ hr' hp (by rw [e]; linarith [mul_le_mul_of_nonneg_left h hb.le, congrArg (· * (sh s p).1) hab])⟩
  have hD : D ⊆ Q := Finset.filter_subset _ _
  refine ⟨D,hD,card_win (by omega),⟨hD.trans hc.1,?_⟩,
    (Finset.sdiff_subset.trans hc.1),?_⟩
  · intro p hp q hq r hr h
    obtain ⟨hr',hb⟩ := between p q r (hD hp) (hD hq) hr h
    apply (mem r hr').mpr
    have := (mem p (hD hp)).mp hp
    have := (mem q (hD hq)).mp hq
    omega
  · intro p hp q hq r hr h
    obtain ⟨hp,hp'⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hq,hq'⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hr',hb⟩ := between p q r hp hq hr h
    refine Finset.mem_sdiff.mpr ⟨hr',?_⟩
    rw [mem r hr']
    rw [mem p hp] at hp'
    rw [mem q hq] at hq'
    omega

theorem anchor_aux {L t Δ B₀ : ℕ} (hB₀ : ThmBound L t Δ B₀)
    {P : Finset Pt} {Del : SimpleGraph Pt} (hL : LineBound P L) (hD : DegBound P Del Δ)
    (hno : ¬ HasClique P Del (t + 1)) {p : Pt} (hp : p ∈ P) :
    ∀ n, ∀ Q : Finset Pt, Q.card = n → BlockerClosed P Q → p ∉ Q →
      ∃ X ⊆ Q, (∀ q ∈ X, ¬ Visible P p q ∨ Del.Adj p q) ∧ Q.card / B₀ ≤ X.card := by
  obtain ⟨s,hs⟩ := generic_projection P
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q hQn hQ hpQ
  by_cases hsmall : B₀ = 0 ∨ Q.card < B₀
  · refine ⟨∅, Finset.empty_subset _, fun q hq => absurd hq (Finset.notMem_empty q), ?_⟩
    rcases hsmall with h | h
    · simp [h]
    · simp [Nat.div_eq_of_lt h]
  · push Not at hsmall
    obtain ⟨hB0, hBle⟩ := hsmall
    have hB0pos : 0 < B₀ := Nat.pos_of_ne_zero hB0
    obtain ⟨D,hsub,hDcard,hDbc,hRbc⟩ := strip_split hQ hs hBle
    have hRcard : (Q \ D).card = Q.card - B₀ := by
      rw [Finset.card_sdiff_of_subset hsub, hDcard]
    obtain ⟨X', hX'R, hX'bad, hX'card⟩ :=
      ih (Q.card - B₀) (by omega) (Q \ D) hRcard hRbc (fun h => hpQ (Finset.sdiff_subset h))
    obtain ⟨K, hKD, hK, hKc⟩ := hB₀.clique_of_blockerClosed hL hD hDbc (by omega)
    have hbad : ∃ q ∈ K, ¬ Visible P p q ∨ Del.Adj p q := by
      by_contra hcon
      push Not at hcon
      exact hno (hasClique_succ_of_extend hK hKc hp (fun h => hpQ (hsub (hKD h))) hcon)
    obtain ⟨q, hqK, hqbad⟩ := hbad
    have hqD : q ∈ D := hKD hqK
    have hqX' : q ∉ X' := fun h => (Finset.mem_sdiff.1 (hX'R h)).2 hqD
    refine ⟨insert q X', Finset.insert_subset (hsub hqD) (hX'R.trans Finset.sdiff_subset),
      ?_, ?_⟩
    · intro r hr
      rw [Finset.mem_insert] at hr
      rcases hr with rfl | hr
      · exact hqbad
      · exact hX'bad r hr
    · rw [Finset.card_insert_of_notMem hqX', Nat.div_eq_sub_div hB0pos hBle]
      rw [hRcard] at hX'card
      omega

/-- **The anchor inequality (§2).**  At least `⌊|Q| / B₀⌋ - Δ` members of `Q` are hidden
from `p`; we state it in the subtraction-free form `⌊|Q| / B₀⌋ ≤ #hidden + Δ`. -/
theorem anchor {L t Δ B₀ : ℕ} (hB₀ : ThmBound L t Δ B₀)
    {P : Finset Pt} {Del : SimpleGraph Pt} (hL : LineBound P L) (hD : DegBound P Del Δ)
    (hno : ¬ HasClique P Del (t + 1)) {p : Pt} (hp : p ∈ P)
    {Q : Finset Pt} (hQ : BlockerClosed P Q) (hpQ : p ∉ Q) :
    ∃ H ⊆ Q, (∀ q ∈ H, ¬ Visible P p q) ∧ Q.card / B₀ ≤ H.card + Δ := by
  classical
  obtain ⟨X, hXQ, hXbad, hXcard⟩ := anchor_aux hB₀ hL hD hno hp Q.card Q rfl hQ hpQ
  refine ⟨X.filter (fun q => ¬ Visible P p q), (Finset.filter_subset _ _).trans hXQ,
    fun q hq => (Finset.mem_filter.1 hq).2, ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := X) (fun q => ¬ Visible P p q)
  have hdel : (X.filter (fun q => ¬ ¬ Visible P p q)).card ≤ Δ := by
    apply hD p hp _ ((Finset.filter_subset _ _).trans (hXQ.trans hQ.1))
    intro q hq
    have h := Finset.mem_filter.1 hq
    rcases hXbad q h.1 with h' | h'
    · exact absurd h' h.2
    · exact h'
  omega

end
end BLBC.Manuscript
