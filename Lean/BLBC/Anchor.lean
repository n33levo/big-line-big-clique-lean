import BLBC.BaseCases

/-!
# The anchor inequality `(1.3)`

Let `B₀` be a threshold of Theorem 1.1 at clique size `t` (for the line bound `L` and
deletion bound `Δ` of the configuration).  If `(P, Del)` has no surviving `K_{t+1}`, then for
every anchor `p ∈ P` and every blocker-closed `Q ⊆ P` omitting `p`, at least
`⌊|Q| / B₀⌋ - Δ` members of `Q` are hidden from `p`.

The manuscript states this for convex restrictions and splits `Q` "in generic projection
order" into blocks.  We prove it for the more general *blocker-closed* subsets
(every convex restriction is blocker-closed, `ConvexRestriction.blockerClosed`) and split `Q`
into initial segments of the lexicographic order, which are blocker-closed
(`LexDownClosed.blockerClosed`, `LexDownClosed.sdiff_blockerClosed`).
-/

namespace BLBC

/-- Core of the anchor inequality: at least `⌊|Q|/B₀⌋` members of `Q` fail to form a
surviving edge with `p`. -/
theorem anchor_aux {L t Δ B₀ : ℕ} (hB₀ : ThmBound L t Δ B₀)
    {P : Finset Pt} {Del : SimpleGraph Pt} (hL : LineBound P L) (hD : DegBound P Del Δ)
    (hno : ¬ HasClique P Del (t + 1)) {p : Pt} (hp : p ∈ P) :
    ∀ n, ∀ Q : Finset Pt, Q.card = n → BlockerClosed P Q → p ∉ Q →
      ∃ X ⊆ Q, (∀ q ∈ X, ¬ Visible P p q ∨ Del.Adj p q) ∧ Q.card / B₀ ≤ X.card := by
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
    obtain ⟨D, hDlex, hDcard⟩ := exists_lexDownClosed Q B₀ hBle
    have hDbc := hDlex.blockerClosed hQ
    have hRbc := hDlex.sdiff_blockerClosed hQ
    have hRcard : (Q \ D).card = Q.card - B₀ := by
      rw [Finset.card_sdiff_of_subset hDlex.1, hDcard]
    obtain ⟨X', hX'R, hX'bad, hX'card⟩ :=
      ih (Q.card - B₀) (by omega) (Q \ D) hRcard hRbc (fun h => hpQ (Finset.sdiff_subset h))
    obtain ⟨K, hKD, hK, hKc⟩ := hB₀.clique_of_blockerClosed hL hD hDbc (by omega)
    have hbad : ∃ q ∈ K, ¬ Visible P p q ∨ Del.Adj p q := by
      by_contra hcon
      push Not at hcon
      exact hno (hasClique_succ_of_extend hK hKc hp (fun h => hpQ (hDlex.1 (hKD h))) hcon)
    obtain ⟨q, hqK, hqbad⟩ := hbad
    have hqD : q ∈ D := hKD hqK
    have hqX' : q ∉ X' := fun h => (Finset.mem_sdiff.1 (hX'R h)).2 hqD
    refine ⟨insert q X', Finset.insert_subset (hDlex.1 hqD) (hX'R.trans Finset.sdiff_subset),
      ?_, ?_⟩
    · intro r hr
      rw [Finset.mem_insert] at hr
      rcases hr with rfl | hr
      · exact hqbad
      · exact hX'bad r hr
    · rw [Finset.card_insert_of_notMem hqX', Nat.div_eq_sub_div hB0pos hBle]
      rw [hRcard] at hX'card
      omega

/-- **The anchor inequality `(1.3)`.**  At least `⌊|Q| / B₀⌋ - Δ` members of `Q` are hidden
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

end BLBC
