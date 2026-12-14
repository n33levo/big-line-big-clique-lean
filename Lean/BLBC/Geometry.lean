import BLBC.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Elementary planar geometry used throughout

* open segments in coordinates;
* blocker-closed subsets, convex restrictions and transfer of visibility/cliques;
* the lexicographic order is "convex" along open segments, which gives blocker-closed
  blocks of any prescribed size (used in place of a generic projection order);
* `2 × 2` determinants and collinearity.
-/

namespace BLBC

open Set

/-! ### Open segments -/

theorem mem_openSegment_iff' {p q r : Pt} :
    r ∈ openSegment ℝ p q ↔ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ r = (1 - θ) • p + θ • q := by
  rw [openSegment_eq_image]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    exact ⟨θ, h0, h1, rfl⟩
  · rintro ⟨θ, h0, h1, rfl⟩
    exact ⟨θ, ⟨h0, h1⟩, rfl⟩

theorem Visible.symm {P : Finset Pt} {p q : Pt} (h : Visible P p q) : Visible P q p :=
  fun r hr hrs => h r hr (by rwa [openSegment_symm])

theorem visible_comm {P : Finset Pt} {p q : Pt} : Visible P p q ↔ Visible P q p :=
  ⟨Visible.symm, Visible.symm⟩

/-! ### Monotonicity of the hypotheses -/

theorem LineBound.mono {P Q : Finset Pt} {L : ℕ} (h : LineBound P L) (hQ : Q ⊆ P) :
    LineBound Q L :=
  fun S hS hcol => h S (hS.trans hQ) hcol

theorem DegBound.mono {P Q : Finset Pt} {Del : SimpleGraph Pt} {Δ : ℕ} (h : DegBound P Del Δ)
    (hQ : Q ⊆ P) : DegBound Q Del Δ :=
  fun p hp T hT hadj => h p (hQ hp) T (hT.trans hQ) hadj

theorem ThmBound.mono {L k Δ B B' : ℕ} (h : ThmBound L k Δ B) (hB : B ≤ B') :
    ThmBound L k Δ B' :=
  fun P Del hcard hL hD => h P Del (hB.trans hcard) hL hD

/-! ### Blocker-closed subsets -/

theorem BlockerClosed.visible {P Q : Finset Pt} (hQ : BlockerClosed P Q) {p q : Pt}
    (hp : p ∈ Q) (hq : q ∈ Q) (hv : Visible Q p q) : Visible P p q :=
  fun r hr hrs => hv r (hQ.2 p hp q hq r hr hrs) hrs

theorem BlockerClosed.trans {P Q R : Finset Pt} (hQ : BlockerClosed P Q)
    (hR : BlockerClosed Q R) : BlockerClosed P R :=
  ⟨hR.1.trans hQ.1, fun p hp q hq r hr hrs =>
    hR.2 p hp q hq r (hQ.2 p (hR.1 hp) q (hR.1 hq) r hr hrs) hrs⟩

theorem blockerClosed_self (P : Finset Pt) : BlockerClosed P P :=
  ⟨subset_rfl, fun _ _ _ _ _ hr _ => hr⟩

theorem ConvexRestriction.blockerClosed {P Q : Finset Pt} (h : ConvexRestriction P Q) :
    BlockerClosed P Q := by
  obtain ⟨hQP, C, hC, hiff⟩ := h
  refine ⟨hQP, fun p hp q hq r hr hrs => (hiff r hr).2 ?_⟩
  exact hC.openSegment_subset ((hiff p (hQP hp)).1 hp) ((hiff q (hQP hq)).1 hq) hrs

theorem IsSurvivingClique.of_blockerClosed {P Q : Finset Pt} {Del : SimpleGraph Pt}
    (hQ : BlockerClosed P Q) {K : Finset Pt} (hK : IsSurvivingClique Q Del K) :
    IsSurvivingClique P Del K :=
  ⟨hK.1.trans hQ.1, fun p hp q hq hpq =>
    ⟨hQ.visible (hK.1 hp) (hK.1 hq) (hK.2 p hp q hq hpq).1, (hK.2 p hp q hq hpq).2⟩⟩

/-- Adding a point that sees every member of a surviving clique through surviving edges. -/
theorem IsSurvivingClique.insert {P : Finset Pt} {Del : SimpleGraph Pt} {K : Finset Pt}
    (hK : IsSurvivingClique P Del K) {p : Pt} (hp : p ∈ P)
    (hvis : ∀ q ∈ K, Visible P p q ∧ ¬ Del.Adj p q) :
    IsSurvivingClique P Del (insert p K) := by
  refine ⟨Finset.insert_subset hp hK.1, ?_⟩
  intro a ha b hb hab
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · exact hvis b hb
  · exact ⟨(hvis a ha).1.symm, fun h => (hvis a ha).2 h.symm⟩
  · exact hK.2 a ha b hb hab

/-- A surviving `K_t` together with a point outside it that has surviving edges to all its
members gives a surviving `K_{t+1}`. -/
theorem hasClique_succ_of_extend {P : Finset Pt} {Del : SimpleGraph Pt} {K : Finset Pt}
    {t : ℕ} (hK : IsSurvivingClique P Del K) (hKc : K.card = t) {p : Pt} (hp : p ∈ P)
    (hpK : p ∉ K) (hvis : ∀ q ∈ K, Visible P p q ∧ ¬ Del.Adj p q) :
    HasClique P Del (t + 1) :=
  ⟨insert p K, hK.insert hp hvis, by rw [Finset.card_insert_of_notMem hpK, hKc]⟩

/-- Apply a threshold of Theorem 1.1 to a blocker-closed subset: its clique survives in the
whole configuration. -/
theorem ThmBound.clique_of_blockerClosed {L t Δ B : ℕ} (hB : ThmBound L t Δ B)
    {P Q : Finset Pt} {Del : SimpleGraph Pt} (hL : LineBound P L) (hD : DegBound P Del Δ)
    (hQ : BlockerClosed P Q) (hcard : B ≤ Q.card) :
    ∃ K ⊆ Q, IsSurvivingClique P Del K ∧ K.card = t := by
  obtain ⟨K, hK, hKc⟩ := hB Q Del hcard (hL.mono hQ.1) (hD.mono hQ.1)
  exact ⟨K, hK.1, hK.of_blockerClosed hQ, hKc⟩

/-! ### Lexicographic blocks -/

theorem lex_le_of_mem_openSegment {p q r : Pt} (h : r ∈ openSegment ℝ p q) :
    toLex r ≤ toLex p ∨ toLex r ≤ toLex q := by
  obtain ⟨θ, h0, h1, rfl⟩ := mem_openSegment_iff'.1 h
  simp only [Prod.Lex.toLex_le_toLex, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · right; left
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hlt)]
  · rcases le_total p.2 q.2 with h2 | h2
    · right; right
      refine ⟨by rw [heq]; ring, ?_⟩
      nlinarith [mul_nonneg (sub_pos.2 h1).le (sub_nonneg.2 h2)]
    · left; right
      refine ⟨by rw [heq]; ring, ?_⟩
      nlinarith [mul_nonneg h0.le (sub_nonneg.2 h2)]
  · left; left
    nlinarith [mul_pos h0 (sub_pos.2 hgt)]

theorem le_lex_of_mem_openSegment {p q r : Pt} (h : r ∈ openSegment ℝ p q) :
    toLex p ≤ toLex r ∨ toLex q ≤ toLex r := by
  obtain ⟨θ, h0, h1, rfl⟩ := mem_openSegment_iff'.1 h
  simp only [Prod.Lex.toLex_le_toLex, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · left; left
    nlinarith [mul_pos h0 (sub_pos.2 hlt)]
  · rcases le_total p.2 q.2 with h2 | h2
    · left; right
      refine ⟨by rw [heq]; ring, ?_⟩
      nlinarith [mul_nonneg h0.le (sub_nonneg.2 h2)]
    · right; right
      refine ⟨by rw [heq]; ring, ?_⟩
      nlinarith [mul_nonneg (sub_pos.2 h1).le (sub_nonneg.2 h2)]
  · right; left
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hgt)]

/-- `D` is an initial segment of `Q` for the lexicographic order. -/
def LexDownClosed (Q D : Finset Pt) : Prop :=
  D ⊆ Q ∧ ∀ x ∈ Q, ∀ y ∈ D, toLex x ≤ toLex y → x ∈ D

theorem exists_lexDownClosed (Q : Finset Pt) :
    ∀ m ≤ Q.card, ∃ D, LexDownClosed Q D ∧ D.card = m := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨∅, ⟨Finset.empty_subset _, fun x _ y hy => absurd hy (Finset.notMem_empty y)⟩, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨D, ⟨hDQ, hD⟩, hDc⟩ := ih (by omega)
    have hne : (Q \ D).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [Finset.sdiff_eq_empty_iff_subset] at h
      have := Finset.card_le_card h
      omega
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (Q \ D) toLex hne
    rw [Finset.mem_sdiff] at ha
    refine ⟨insert a D, ⟨Finset.insert_subset ha.1 hDQ, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_insert] at hy ⊢
      rcases hy with rfl | hy
      · by_cases hxD : x ∈ D
        · exact Or.inr hxD
        · left
          have h1 := hmin x (Finset.mem_sdiff.2 ⟨hx, hxD⟩)
          exact toLex.injective (le_antisymm hxy h1)
      · exact Or.inr (hD x hx y hy hxy)
    · rw [Finset.card_insert_of_notMem ha.2, hDc]

theorem LexDownClosed.blockerClosed {P Q D : Finset Pt} (hQ : BlockerClosed P Q)
    (hD : LexDownClosed Q D) : BlockerClosed P D := by
  refine ⟨hD.1.trans hQ.1, fun p hp q hq r hr hrs => ?_⟩
  have hrQ : r ∈ Q := hQ.2 p (hD.1 hp) q (hD.1 hq) r hr hrs
  rcases lex_le_of_mem_openSegment hrs with h | h
  · exact hD.2 r hrQ p hp h
  · exact hD.2 r hrQ q hq h

theorem LexDownClosed.sdiff_blockerClosed {P Q D : Finset Pt} (hQ : BlockerClosed P Q)
    (hD : LexDownClosed Q D) : BlockerClosed P (Q \ D) := by
  refine ⟨Finset.sdiff_subset.trans hQ.1, fun p hp q hq r hr hrs => ?_⟩
  rw [Finset.mem_sdiff] at hp hq ⊢
  refine ⟨hQ.2 p hp.1 q hq.1 r hr hrs, fun hrD => ?_⟩
  rcases le_lex_of_mem_openSegment hrs with h | h
  · exact hp.2 (hD.2 p hp.1 r hrD h)
  · exact hq.2 (hD.2 q hq.1 r hrD h)

/-! ### Determinants and collinearity -/

theorem exists_smul_of_det2_eq_zero {u v : Pt} (hu : u ≠ 0) (h : det2 u v = 0) :
    ∃ r : ℝ, v = r • u := by
  unfold det2 at h
  by_cases ha : u.1 = 0
  · have hb : u.2 ≠ 0 := fun hb => hu (Prod.ext ha hb)
    have hv1 : v.1 = 0 := by
      rw [ha, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.1 h).resolve_left hb
    refine ⟨v.2 / u.2, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul, ha, hv1, mul_zero]
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
  · refine ⟨v.1 / u.1, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]
      field_simp
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff ha]
      linear_combination h

theorem eq_zero_of_det2 {u v x : Pt} (huv : det2 u v ≠ 0) (hu : det2 u x = 0)
    (hv : det2 v x = 0) : x = 0 := by
  unfold det2 at *
  have he : x.1 * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination v.1 * hu - u.1 * hv
  have hf : x.2 * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination v.2 * hu - u.2 * hv
  exact Prod.ext ((mul_eq_zero.1 he).resolve_right huv) ((mul_eq_zero.1 hf).resolve_right huv)

theorem det2_self (u : Pt) : det2 u u = 0 := by
  unfold det2; ring

theorem det2_smul_right (u v : Pt) (r : ℝ) : det2 u (r • v) = r * det2 u v := by
  unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem det2_smul_left (u v : Pt) (r : ℝ) : det2 (r • u) v = r * det2 u v := by
  unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem det2_sub_right (u v w : Pt) : det2 u (v - w) = det2 u v - det2 u w := by
  unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring

theorem det2_add_right (u v w : Pt) : det2 u (v + w) = det2 u v + det2 u w := by
  unfold det2; simp only [Prod.fst_add, Prod.snd_add]; ring

theorem det2_neg_right (u v : Pt) : det2 u (-v) = -det2 u v := by
  unfold det2; simp only [Prod.fst_neg, Prod.snd_neg]; ring

theorem det2_comm (u v : Pt) : det2 u v = -det2 v u := by
  unfold det2; ring

/-- A set containing `p` all of whose points `q` satisfy `det(v, q - p) = 0` for a fixed
nonzero `v` is collinear. -/
theorem collinear_of_det2 {s : Set Pt} {p v : Pt} (hp : p ∈ s) (hv : v ≠ 0)
    (h : ∀ q ∈ s, det2 v (q - p) = 0) : Collinear ℝ s := by
  rw [collinear_iff_of_mem hp]
  refine ⟨v, fun q hq => ?_⟩
  obtain ⟨r, hr⟩ := exists_smul_of_det2_eq_zero hv (h q hq)
  exact ⟨r, by rw [vadd_eq_add, ← hr, sub_add_cancel]⟩

/-- If `r` lies on the open segment `(p, q)` then `det(q - p, r - p) = 0`. -/
theorem det2_of_mem_openSegment {p q r : Pt} (h : r ∈ openSegment ℝ p q) :
    det2 (q - p) (r - p) = 0 := by
  obtain ⟨θ, -, -, rfl⟩ := mem_openSegment_iff'.1 h
  have : (1 - θ) • p + θ • q - p = θ • (q - p) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [this, det2_smul_right, det2_self, mul_zero]

end BLBC
