import BLBC.Geometry

/-!
# Base cases `k = 0, 1, 2` of Theorem 1.1 (Section 1.1)

For `k = 2` we follow the manuscript: from a point `p`, the nearest point of `P` on each ray
is visible from `p`, and each such ray carries at most `L - 1` other points, so `p` has at
least `(|P| - 1)/(L - 1)` visible partners; at most `Δ` of these edges are deleted.
We obtain the explicit threshold `B(L, 2, Δ) = Δ (L - 1) + 2`.
-/

namespace BLBC

open Set

theorem isSurvivingClique_empty (P : Finset Pt) (Del : SimpleGraph Pt) :
    IsSurvivingClique P Del ∅ :=
  ⟨Finset.empty_subset _, fun p hp => absurd hp (Finset.notMem_empty p)⟩

theorem isSurvivingClique_singleton {P : Finset Pt} (Del : SimpleGraph Pt) {p : Pt}
    (hp : p ∈ P) : IsSurvivingClique P Del {p} := by
  refine ⟨Finset.singleton_subset_iff.2 hp, fun a ha b hb hab => ?_⟩
  rw [Finset.mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hab

theorem thmBound_zero (L Δ : ℕ) : ThmBound L 0 Δ 0 :=
  fun P Del _ _ _ => ⟨∅, isSurvivingClique_empty P Del, rfl⟩

theorem thmBound_one (L Δ : ℕ) : ThmBound L 1 Δ 1 := by
  intro P Del hcard _ _
  obtain ⟨p, hp⟩ : P.Nonempty := Finset.card_pos.1 (by omega)
  exact ⟨{p}, isSurvivingClique_singleton Del hp, Finset.card_singleton p⟩

/-- Euclidean dot product (used only as an auxiliary ordering along a segment). -/
def dot (u v : Pt) : ℝ := u.1 * v.1 + u.2 * v.2

theorem dot_smul_left (c : ℝ) (u v : Pt) : dot (c • u) v = c * dot u v := by
  unfold dot; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem dot_self_pos {u : Pt} (hu : u ≠ 0) : 0 < dot u u := by
  unfold dot
  by_contra h
  push Not at h
  have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  exact hu (Prod.ext h1 h2)

theorem eq_add_smul_of_mem_segment {p q r : Pt} (h : r ∈ segment ℝ p q) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ r = p + θ • (q - p) := by
  rw [segment_eq_image'] at h
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨θ, h0, h1, rfl⟩

theorem eq_add_smul_of_mem_openSegment {p q r : Pt} (h : r ∈ openSegment ℝ p q) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ r = p + θ • (q - p) := by
  rw [openSegment_eq_image'] at h
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨θ, h0, h1, rfl⟩

/-- **Visible partners of a point.** If `P` has at most `L` points on a line and `p ∈ P`, then
there is a set `V` of points visible from `p` with `|P| - 1 ≤ (L - 1) |V|`. -/
theorem exists_visible_partners {P : Finset Pt} {L : ℕ} (hL : LineBound P L) {p : Pt}
    (hp : p ∈ P) :
    ∃ V ⊆ P.erase p, (∀ v ∈ V, Visible P p v) ∧ (P.erase p).card ≤ (L - 1) * V.card := by
  classical
  -- the points of `P` other than `p` on the closed segment `[p, q]`
  let A : Pt → Finset Pt := fun q => (P.erase p).filter (fun r => r ∈ segment ℝ p q)
  have hAne : ∀ q ∈ P.erase p, (A q).Nonempty :=
    fun q hq => ⟨q, Finset.mem_filter.2 ⟨hq, right_mem_segment ℝ p q⟩⟩
  have hnear : ∀ q ∈ P.erase p, ∃ v ∈ A q, ∀ r ∈ A q,
      dot (v - p) (q - p) ≤ dot (r - p) (q - p) :=
    fun q hq => Finset.exists_min_image _ _ (hAne q hq)
  choose! near hnearA hnearmin using hnear
  -- basic facts about `near q`
  have hnear_mem : ∀ q ∈ P.erase p, near q ∈ P.erase p :=
    fun q hq => (Finset.mem_filter.1 (hnearA q hq)).1
  have hnear_seg : ∀ q ∈ P.erase p, near q ∈ segment ℝ p q :=
    fun q hq => (Finset.mem_filter.1 (hnearA q hq)).2
  have hnear_ne : ∀ q ∈ P.erase p, near q ≠ p :=
    fun q hq => (Finset.mem_erase.1 (hnear_mem q hq)).1
  -- `near q = p + θ (q - p)` with `0 < θ ≤ 1`
  have hnear_param : ∀ q ∈ P.erase p, ∃ θ : ℝ, 0 < θ ∧ near q = p + θ • (q - p) := by
    intro q hq
    obtain ⟨θ, h0, -, hθ⟩ := eq_add_smul_of_mem_segment (hnear_seg q hq)
    refine ⟨θ, lt_of_le_of_ne h0 ?_, hθ⟩
    rintro rfl
    apply hnear_ne q hq
    rw [hθ, zero_smul, add_zero]
  -- each `near q` is visible from `p`
  have hvis : ∀ q ∈ P.erase p, Visible P p (near q) := by
    intro q hq r hr hrs
    have hqp : q ≠ p := (Finset.mem_erase.1 hq).1
    have hr_seg : r ∈ segment ℝ p q :=
      (convex_segment p q).segment_subset (left_mem_segment ℝ p q) (hnear_seg q hq)
        (openSegment_subset_segment ℝ p (near q) hrs)
    have hrp : r ≠ p := by
      rintro rfl
      exact hnear_ne q hq ((left_mem_openSegment_iff).1 hrs).symm
    have hrA : r ∈ A q := Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hrp, hr⟩, hr_seg⟩
    have hmin := hnearmin q hq r hrA
    obtain ⟨θ', hθ'0, hθ'⟩ := hnear_param q hq
    obtain ⟨θ, hθ0, hθ1, hθ⟩ := eq_add_smul_of_mem_openSegment hrs
    have e1 : near q - p = θ' • (q - p) := by rw [hθ']; abel
    have e2 : r - p = (θ * θ') • (q - p) := by rw [hθ, e1, smul_smul]; abel
    rw [e1, e2, dot_smul_left, dot_smul_left] at hmin
    have hpos := dot_self_pos (sub_ne_zero.2 hqp)
    nlinarith [mul_pos (mul_pos hθ'0 hpos) (sub_pos.2 hθ1)]
  refine ⟨(P.erase p).image near, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
    exact hnear_mem q hq
  · intro v hv
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
    exact hvis q hq
  · apply Finset.card_le_mul_card_image
    intro b hb
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.1 hb
    set F := (P.erase p).filter (fun a => near a = near q₀) with hF
    have hcol : Collinear ℝ ((insert p F : Finset Pt) : Set Pt) := by
      apply collinear_of_det2 (p := p) (v := near q₀ - p)
      · simp
      · exact sub_ne_zero.2 (hnear_ne q₀ hq₀)
      · intro q hq
        rw [Finset.coe_insert, Set.mem_insert_iff] at hq
        rcases hq with rfl | hq
        · rw [sub_self]; unfold det2; simp
        · have hq' := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
          obtain ⟨θ, -, hθ⟩ := hnear_param q hq'.1
          rw [← hq'.2, hθ, add_sub_cancel_left, det2_smul_left, det2_self, mul_zero]
    have hsub : insert p F ⊆ P :=
      Finset.insert_subset hp (Finset.filter_subset _ _ |>.trans (Finset.erase_subset p P))
    have hle := hL _ hsub hcol
    have hpF : p ∉ F := fun h => by
      have := (Finset.mem_filter.1 h).1
      simp at this
    rw [Finset.card_insert_of_notMem hpF] at hle
    omega

/-- **Base case `k = 2`.** -/
theorem thmBound_two (L Δ : ℕ) : ThmBound L 2 Δ (Δ * (L - 1) + 2) := by
  intro P Del hcard hL hD
  obtain ⟨p, hp⟩ : P.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨V, hVsub, hVvis, hVcard⟩ := exists_visible_partners hL hp
  have hcardErase : (P.erase p).card = P.card - 1 := Finset.card_erase_of_mem hp
  by_cases hall : ∀ v ∈ V, Del.Adj p v
  · exfalso
    have hVΔ : V.card ≤ Δ := hD p hp V (hVsub.trans (Finset.erase_subset p P)) hall
    have h1 : (L - 1) * V.card ≤ (L - 1) * Δ := Nat.mul_le_mul_left _ hVΔ
    have h2 : (L - 1) * Δ = Δ * (L - 1) := Nat.mul_comm _ _
    omega
  · push Not at hall
    obtain ⟨v, hvV, hvDel⟩ := hall
    have hvP : v ∈ P.erase p := hVsub hvV
    have hvp : v ≠ p := (Finset.mem_erase.1 hvP).1
    refine ⟨insert p {v}, ?_, ?_⟩
    · refine (isSurvivingClique_singleton Del (Finset.mem_of_mem_erase hvP)).insert hp ?_
      intro q hq
      rw [Finset.mem_singleton] at hq
      subst hq
      exact ⟨hVvis q hvV, hvDel⟩
    · rw [Finset.card_insert_of_notMem (by simpa using hvp.symm), Finset.card_singleton]

theorem pred_zero : Pred 0 := fun L Δ => ⟨0, thmBound_zero L Δ⟩
theorem pred_one : Pred 1 := fun L Δ => ⟨1, thmBound_one L Δ⟩
theorem pred_two : Pred 2 := fun L Δ => ⟨Δ * (L - 1) + 2, thmBound_two L Δ⟩

end BLBC
