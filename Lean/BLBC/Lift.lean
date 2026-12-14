import BLBC.Anchor

/-!
# Lemma 3.1: coplanarity of a finite lift

Labels are the points of a blocker-closed subset `S` of an admissible configuration `(P, Del)`.
Each label `i` is given real coordinates `(x i, H i, U i)`, coincidences allowed, such that

1. the points `(x i, H i)` are not all collinear, and every original blocker projects to the
   closed segment of the projected endpoints;
2. each `x`-value occurs at most `B₀` times;
3. for labels with distinct `x`-values there are no deleted visible edges, and every original
   blocker lies on the open three-dimensional segment.

If `|S|` is at least a threshold depending only on `t, B₀` and the inductive hypothesis
`Pred t`, then `U i = a + b x i + c H i` for constants `a, b, c`.
-/

namespace BLBC

open Set

/-- Points of `ℝ³`. -/
abbrev Pt3 := ℝ × ℝ × ℝ

/-- The hypotheses of Lemma 3.1. -/
structure LiftHyp (L t Δ B₀ : ℕ) (P : Finset Pt) (Del : SimpleGraph Pt) (S : Finset Pt)
    (x H U : Pt → ℝ) : Prop where
  /-- `B₀` is a threshold of Theorem 1.1 at clique size `t`. -/
  thm : ThmBound L t Δ B₀
  /-- the ambient configuration is admissible -/
  adm : Admissible L t Δ P Del
  /-- the labels carry all blocker lists of the configuration -/
  closed : BlockerClosed P S
  /-- (1) the projected labels are not all collinear -/
  noncol : ¬ Collinear ℝ ((fun i => ((x i, H i) : ℝ × ℝ)) '' (S : Set Pt))
  /-- (1) every original blocker projects to the closed segment of the projected endpoints -/
  seg : ∀ i ∈ S, ∀ j ∈ S, ∀ s ∈ P, s ∈ openSegment ℝ i j →
    ((x s, H s) : ℝ × ℝ) ∈ segment ℝ ((x i, H i) : ℝ × ℝ) (x j, H j)
  /-- (2) each `x`-value occurs at most `B₀` times -/
  mult : ∀ i ∈ S, ∀ T ⊆ S, (∀ j ∈ T, x j = x i) → T.card ≤ B₀
  /-- (3) no deleted visible edges between labels with distinct `x`-values -/
  nodel : ∀ i ∈ S, ∀ j ∈ S, x i ≠ x j → Visible P i j → ¬ Del.Adj i j
  /-- (3) blockers of pairs with distinct `x`-values lie on the open 3D segment -/
  open3 : ∀ i ∈ S, ∀ j ∈ S, x i ≠ x j → ∀ s ∈ P, s ∈ openSegment ℝ i j →
    ((x s, H s, U s) : Pt3) ∈ openSegment ℝ ((x i, H i, U i) : Pt3) (x j, H j, U j)

/-! ### General facts used in the proof -/

/-- A blocker-closed set all of whose members have surviving edges to an outside point `p`
has fewer than `B₀` elements (else a surviving `K_t` inside it would extend by `p`). -/
theorem card_lt_of_surv {L t Δ B₀ : ℕ} (hB₀ : ThmBound L t Δ B₀) {P : Finset Pt}
    {Del : SimpleGraph Pt} (hadm : Admissible L t Δ P Del) {Y : Finset Pt}
    (hY : BlockerClosed P Y) {p : Pt} (hp : p ∈ P) (hpY : p ∉ Y)
    (hsurv : ∀ r ∈ Y, Visible P p r ∧ ¬ Del.Adj p r) : Y.card < B₀ := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨K, hKY, hK, hKc⟩ := hB₀.clique_of_blockerClosed hadm.1 hadm.2.1 hY hle
  exact hadm.2.2 (hasClique_succ_of_extend hK hKc hp (fun h => hpY (hKY h))
    (fun q hq => hsurv q (hKY hq)))

/-- **Clique from a planar model.**  A planar point set `Λ` with its own line and deletion
bounds, whose points are represented injectively by points of `P` so that surviving edges of
the model give surviving edges of the representatives, and all of whose representatives have
surviving edges to `p`, cannot have `B'` points if `B'` is a threshold of Theorem 1.1. -/
theorem hasClique_of_model {L' t Δ' B' : ℕ} (hB' : ThmBound L' t Δ' B') {P : Finset Pt}
    {Del : SimpleGraph Pt} (Λ : Finset Pt) (Del' : SimpleGraph Pt) (rep : Pt → Pt) {p : Pt}
    (hcard : B' ≤ Λ.card) (hLΛ : LineBound Λ L') (hDΛ : DegBound Λ Del' Δ')
    (hpP : p ∈ P) (hrepP : ∀ a ∈ Λ, rep a ∈ P) (hrepp : ∀ a ∈ Λ, rep a ≠ p)
    (hinj : Set.InjOn rep Λ)
    (hpair : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → Visible Λ a b → ¬ Del'.Adj a b →
      Visible P (rep a) (rep b) ∧ ¬ Del.Adj (rep a) (rep b))
    (hp : ∀ a ∈ Λ, Visible P p (rep a) ∧ ¬ Del.Adj p (rep a)) :
    HasClique P Del (t + 1) := by
  classical
  obtain ⟨K', ⟨hK'Λ, hK'⟩, hK'c⟩ := hB' Λ Del' hcard hLΛ hDΛ
  have hinjK : Set.InjOn rep K' := hinj.mono (by exact_mod_cast hK'Λ)
  have hK : IsSurvivingClique P Del (K'.image rep) := by
    refine ⟨fun u hu => ?_, fun u hu v hv huv => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
      exact hrepP a (hK'Λ ha)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
      have hab : a ≠ b := fun h => huv (h ▸ rfl)
      exact hpair a (hK'Λ ha) b (hK'Λ hb) hab (hK' a ha b hb hab).1 (hK' a ha b hb hab).2
  refine hasClique_succ_of_extend hK ?_ hpP ?_ ?_
  · rw [Finset.card_image_of_injOn hinjK, hK'c]
  · intro h
    obtain ⟨a, ha, hap⟩ := Finset.mem_image.1 h
    exact hrepp a (hK'Λ ha) hap
  · intro q hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hq
    exact hp a (hK'Λ ha)

/-- Degree bound for the graph joining distinct points with equal value of a function, when
each value is taken at most `B` times. -/
theorem degBound_fromRel_eq {Λ : Finset Pt} (f : Pt → ℝ) (B : ℕ)
    (hmult : ∀ a ∈ Λ, ∀ T ⊆ Λ, (∀ b ∈ T, f b = f a) → T.card ≤ B) :
    DegBound Λ (SimpleGraph.fromRel (fun a b => f a = f b)) B := by
  intro a ha T hT hadj
  apply hmult a ha T hT
  intro b hb
  have := (SimpleGraph.fromRel_adj _ a b).1 (hadj b hb)
  rcases this.2 with h | h
  · exact h.symm
  · exact h

/-! ### Coordinates -/

theorem mem_openSegment3 {a b c : Pt3} (h : c ∈ openSegment ℝ a b) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ c.1 = (1 - θ) * a.1 + θ * b.1 ∧
      c.2.1 = (1 - θ) * a.2.1 + θ * b.2.1 ∧ c.2.2 = (1 - θ) * a.2.2 + θ * b.2.2 := by
  rw [openSegment_eq_image] at h
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨θ, h0, h1, by simp, by simp, by simp⟩

theorem mem_segment2 {a b c : Pt} (h : c ∈ segment ℝ a b) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ c.1 = (1 - θ) * a.1 + θ * b.1 ∧ c.2 = (1 - θ) * a.2 + θ * b.2 := by
  rw [segment_eq_image] at h
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨θ, h0, h1, by simp, by simp⟩

theorem mem_openSegment2_of {a b c : Pt} (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1)
    (h : c = (1 - θ) • a + θ • b) : c ∈ openSegment ℝ a b := by
  rw [openSegment_eq_image]
  exact ⟨θ, ⟨h0, h1⟩, h.symm⟩

namespace LiftHyp

variable {L t Δ B₀ : ℕ} {P : Finset Pt} {Del : SimpleGraph Pt} {S : Finset Pt}
  {x H U : Pt → ℝ}

theorem open3' (h : LiftHyp L t Δ B₀ P Del S x H U) {i j s : Pt} (hi : i ∈ S) (hj : j ∈ S)
    (hx : x i ≠ x j) (hs : s ∈ P) (hseg : s ∈ openSegment ℝ i j) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ x s = (1 - θ) * x i + θ * x j ∧
      H s = (1 - θ) * H i + θ * H j ∧ U s = (1 - θ) * U i + θ * U j :=
  mem_openSegment3 (h.open3 i hi j hj hx s hs hseg)

theorem seg' (h : LiftHyp L t Δ B₀ P Del S x H U) {i j s : Pt} (hi : i ∈ S) (hj : j ∈ S)
    (hs : s ∈ P) (hseg : s ∈ openSegment ℝ i j) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x s = (1 - θ) * x i + θ * x j ∧ H s = (1 - θ) * H i + θ * H j :=
  mem_segment2 (h.seg i hi j hj s hs hseg)

theorem mem_S_of_blocker (h : LiftHyp L t Δ B₀ P Del S x H U) {i j s : Pt} (hi : i ∈ S)
    (hj : j ∈ S) (hs : s ∈ P) (hseg : s ∈ openSegment ℝ i j) : s ∈ S :=
  h.closed.2 i hi j hj s hs hseg

theorem mem_P (h : LiftHyp L t Δ B₀ P Del S x H U) {i : Pt} (hi : i ∈ S) : i ∈ P :=
  h.closed.1 hi

/-- A set of labels with a common `x`-value has at most `B₀` members. -/
theorem card_le_of_const_x (h : LiftHyp L t Δ B₀ P Del S x H U) {T : Finset Pt} (hT : T ⊆ S)
    {c : ℝ} (hc : ∀ j ∈ T, x j = c) : T.card ≤ B₀ := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  · exact h.mult i₀ (hT hi₀) T hT (fun j hj => (hc j hj).trans (hc i₀ hi₀).symm)

/-! ### Step 1: every non-vertical line of the `(x, H)`-plane has at most `3 B₀` labels -/

/-- **Every non-vertical line of the `(x,H)`-plane carries at most `3 B₀` labels**, counting
coincidences.  The line is `{z | det(w, z - z₀) = 0}` with `w.1 ≠ 0`. -/
theorem line2_bound (h : LiftHyp L t Δ B₀ P Del S x H U) (z₀ w : Pt) (hw : w.1 ≠ 0)
    (T : Finset Pt) (hT : T ⊆ S)
    (hTl : ∀ i ∈ T, det2 w (((x i, H i) : Pt) - z₀) = 0) : T.card ≤ 3 * B₀ := by
  classical
  set φ : Pt → ℝ := fun i => det2 w (((x i, H i) : Pt) - z₀) with hφ
  have hw0 : w ≠ 0 := fun h0 => hw (by rw [h0]; rfl)
  -- some label is off the line
  have hoff : ∃ i ∈ S, φ i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h.noncol
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨z₀, w, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨r, hr⟩ := exists_smul_of_det2_eq_zero hw0 (hcon i hi)
    exact ⟨r, by rw [vadd_eq_add, ← hr, sub_add_cancel]⟩
  -- a nearest label off the line
  set Off := S.filter (fun i => φ i ≠ 0) with hOff
  have hOffne : Off.Nonempty := by
    obtain ⟨i, hi, hφi⟩ := hoff
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hφi⟩⟩
  obtain ⟨p, hpOff, hpmin⟩ := Finset.exists_min_image Off (fun i => |φ i|) hOffne
  obtain ⟨hpS, hφp⟩ := Finset.mem_filter.1 hpOff
  have hpP := h.mem_P hpS
  -- labels on the line with a different abscissa have surviving edges to `p`
  have hsurv : ∀ r ∈ S, φ r = 0 → x r ≠ x p → Visible P p r ∧ ¬ Del.Adj p r := by
    intro r hr hφr hxr
    have hvis : Visible P p r := by
      intro s hsP hsseg
      obtain ⟨θ, h0, h1, hxs, hHs, -⟩ := h.open3' hpS hr (Ne.symm hxr) hsP hsseg
      have hsS := h.mem_S_of_blocker hpS hr hsP hsseg
      have hφs : φ s = (1 - θ) * φ p + θ * φ r := by
        simp only [hφ, det2, Prod.fst_sub, Prod.snd_sub]
        rw [hxs, hHs]; ring
      rw [hφr, mul_zero, add_zero] at hφs
      have hpos : 0 < |φ p| := abs_pos.2 hφp
      have habs : |φ s| = (1 - θ) * |φ p| := by
        rw [hφs, abs_mul, abs_of_pos (by linarith)]
      have hsOff : s ∈ Off := Finset.mem_filter.2 ⟨hsS, by
        intro h0'
        rw [h0', abs_zero] at habs
        nlinarith⟩
      have := hpmin s hsOff
      nlinarith
    exact ⟨hvis, h.nodel p hpS r hr (Ne.symm hxr) hvis⟩
  -- the three groups of labels on the line
  set Lt := S.filter (fun i => φ i = 0 ∧ x i < x p) with hLt
  set Gt := S.filter (fun i => φ i = 0 ∧ x p < x i) with hGt
  set Eq := S.filter (fun i => x i = x p) with hEq
  -- each side group is blocker-closed
  have hside : ∀ (side : ℝ → Prop),
      (∀ a b θ : ℝ, side a → side b → 0 ≤ θ → θ ≤ 1 → side ((1 - θ) * a + θ * b)) →
      BlockerClosed P (S.filter (fun i => φ i = 0 ∧ side (x i))) := by
    intro side hconv
    refine ⟨(Finset.filter_subset _ _).trans h.closed.1, ?_⟩
    intro i hi j hj s hsP hsseg
    obtain ⟨hiS, hφi, hsi⟩ := Finset.mem_filter.1 hi
    obtain ⟨hjS, hφj, hsj⟩ := Finset.mem_filter.1 hj
    obtain ⟨θ, h0, h1, hxs, hHs⟩ := h.seg' hiS hjS hsP hsseg
    refine Finset.mem_filter.2 ⟨h.mem_S_of_blocker hiS hjS hsP hsseg, ?_, ?_⟩
    · have : φ s = (1 - θ) * φ i + θ * φ j := by
        simp only [hφ, det2, Prod.fst_sub, Prod.snd_sub]
        rw [hxs, hHs]; ring
      rw [this, hφi, hφj]; ring
    · rw [hxs]; exact hconv _ _ _ hsi hsj h0 h1
  have hLtbc : BlockerClosed P Lt := hside (fun a => a < x p) (fun a b θ ha hb h0 h1 => by
    rcases eq_or_lt_of_le h0 with h0 | h0
    · rw [← h0]; linarith
    · nlinarith)
  have hGtbc : BlockerClosed P Gt := hside (fun a => x p < a) (fun a b θ ha hb h0 h1 => by
    rcases eq_or_lt_of_le h0 with h0 | h0
    · rw [← h0]; linarith
    · nlinarith)
  have hLtcard : Lt.card < B₀ := by
    refine card_lt_of_surv h.thm h.adm hLtbc hpP (fun hp => ?_) (fun r hr => ?_)
    · exact hφp (Finset.mem_filter.1 hp).2.1
    · obtain ⟨hrS, hφr, hxr⟩ := Finset.mem_filter.1 hr
      exact hsurv r hrS hφr (ne_of_lt hxr)
  have hGtcard : Gt.card < B₀ := by
    refine card_lt_of_surv h.thm h.adm hGtbc hpP (fun hp => ?_) (fun r hr => ?_)
    · exact hφp (Finset.mem_filter.1 hp).2.1
    · obtain ⟨hrS, hφr, hxr⟩ := Finset.mem_filter.1 hr
      exact hsurv r hrS hφr (ne_of_gt hxr)
  have hEqcard : Eq.card ≤ B₀ :=
    h.card_le_of_const_x (Finset.filter_subset _ _) (fun j hj => (Finset.mem_filter.1 hj).2)
  have hTsub : T ⊆ Lt ∪ Gt ∪ Eq := by
    intro i hi
    have hiS := hT hi
    have hφi : φ i = 0 := hTl i hi
    rcases lt_trichotomy (x i) (x p) with hlt | heq | hgt
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hiS, hφi, hlt⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hiS, heq⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hiS, hφi, hgt⟩))
  calc T.card ≤ (Lt ∪ Gt ∪ Eq).card := Finset.card_le_card hTsub
    _ ≤ (Lt ∪ Gt).card + Eq.card := Finset.card_union_le _ _
    _ ≤ Lt.card + Gt.card + Eq.card := by gcongr; exact Finset.card_union_le _ _
    _ ≤ 3 * B₀ := by omega

/-- **Every line of `ℝ³` carries at most `3 B₀` lifted labels**, counting coincidences. -/
theorem line3_bound (h : LiftHyp L t Δ B₀ P Del S x H U) (y₀ v : Pt3) (T : Finset Pt)
    (hT : T ⊆ S) (hTl : ∀ i ∈ T, ∃ c : ℝ, ((x i, H i, U i) : Pt3) = y₀ + c • v) :
    T.card ≤ 3 * B₀ := by
  by_cases hv : v.1 = 0
  · have : T.card ≤ B₀ := by
      apply h.card_le_of_const_x hT (c := y₀.1)
      intro j hj
      obtain ⟨c, hc⟩ := hTl j hj
      have := congrArg Prod.fst hc
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hv, mul_zero, add_zero] at this
      exact this
    omega
  · apply h.line2_bound (y₀.1, y₀.2.1) (v.1, v.2.1) hv T hT
    intro i hi
    obtain ⟨c, hc⟩ := hTl i hi
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg (fun y : Pt3 => y.2.1) hc
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    unfold det2
    simp only [Prod.fst_sub, Prod.snd_sub]
    rw [h1, h2]; ring

/-! ### Step 2: a plane missing some label carries at most `B₀ + 2 B₀ C` labels -/

/-- The dot product of `ℝ³`; planes are `{y | dot3 n y = κ}`. -/
def dot3 (n y : Pt3) : ℝ := n.1 * y.1 + n.2.1 * y.2.1 + n.2.2 * y.2.2

theorem plane_bound (h : LiftHyp L t Δ B₀ P Del S x H U) {C : ℕ}
    (hC : ThmBound (3 * B₀) t B₀ C) (n : Pt3) (κ : ℝ)
    (hoff : ∃ i ∈ S, dot3 n (x i, H i, U i) ≠ κ) (T : Finset Pt) (hT : T ⊆ S)
    (hTpl : ∀ i ∈ T, dot3 n (x i, H i, U i) = κ) : T.card ≤ B₀ + 2 * B₀ * C := by
  classical
  by_cases hn : n.2.1 = 0 ∧ n.2.2 = 0
  · -- a "vertical" plane `n.1 * x = κ`
    obtain ⟨hn2, hn3⟩ := hn
    by_cases hn1 : n.1 = 0
    · have hT0 : T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨j, -, hj'⟩ := hoff
        apply hj'
        have h1 := hTpl i hi
        simp only [dot3, hn1, hn2, hn3, zero_mul, add_zero] at h1 ⊢
        exact h1
      rw [hT0]; simp
    · have : T.card ≤ B₀ := by
        apply h.card_le_of_const_x hT (c := κ / n.1)
        intro j hj
        have h1 := hTpl j hj
        simp only [dot3, hn2, hn3, zero_mul, add_zero] at h1
        rw [eq_div_iff hn1, mul_comm]
        exact h1
      exact this.trans (Nat.le_add_right _ _)
  · have hN : 0 < n.2.1 ^ 2 + n.2.2 ^ 2 := by
      rcases not_and_or.1 hn with h2 | h3
      · have := pow_pos (abs_pos.2 h2) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg n.2.2]
      · have := pow_pos (abs_pos.2 h3) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg n.2.1]
    have hN0 : n.2.1 ^ 2 + n.2.2 ^ 2 ≠ 0 := ne_of_gt hN
    set ψ : Pt → ℝ := fun i => dot3 n (x i, H i, U i) - κ with hψ
    have hψcomb : ∀ i j s : Pt, ∀ θ : ℝ, x s = (1 - θ) * x i + θ * x j →
        H s = (1 - θ) * H i + θ * H j → U s = (1 - θ) * U i + θ * U j →
        ψ s = (1 - θ) * ψ i + θ * ψ j := by
      intro i j s θ hx hH hU
      simp only [hψ, dot3]
      rw [hx, hH, hU]; ring
    -- a nearest label off the plane
    set Off := S.filter (fun i => ψ i ≠ 0) with hOff
    have hOffne : Off.Nonempty := by
      obtain ⟨i, hi, hi'⟩ := hoff
      exact ⟨i, Finset.mem_filter.2 ⟨hi, sub_ne_zero.2 hi'⟩⟩
    obtain ⟨p, hpOff, hpmin⟩ := Finset.exists_min_image Off (fun i => |ψ i|) hOffne
    obtain ⟨hpS, hψp⟩ := Finset.mem_filter.1 hpOff
    have hpP := h.mem_P hpS
    -- labels on the plane with a different abscissa have surviving edges to `p`
    have hsurv : ∀ r ∈ S, ψ r = 0 → x r ≠ x p → Visible P p r ∧ ¬ Del.Adj p r := by
      intro r hr hψr hxr
      have hvis : Visible P p r := by
        intro s hsP hsseg
        obtain ⟨θ, h0, h1, hxs, hHs, hUs⟩ := h.open3' hpS hr (Ne.symm hxr) hsP hsseg
        have hsS := h.mem_S_of_blocker hpS hr hsP hsseg
        have hψs := hψcomb p r s θ hxs hHs hUs
        rw [hψr, mul_zero, add_zero] at hψs
        have hpos : 0 < |ψ p| := abs_pos.2 hψp
        have habs : |ψ s| = (1 - θ) * |ψ p| := by
          rw [hψs, abs_mul, abs_of_pos (by linarith)]
        have hsOff : s ∈ Off := Finset.mem_filter.2 ⟨hsS, by
          intro h0'
          rw [h0', abs_zero] at habs
          nlinarith⟩
        have := hpmin s hsOff
        nlinarith
      exact ⟨hvis, h.nodel p hpS r hr (Ne.symm hxr) hvis⟩
    -- planar model coordinates on the plane, and their inverse
    set ρ : Pt → Pt := fun i => (x i, n.2.2 * H i - n.2.1 * U i) with hρ
    set σ : Pt → Pt3 := fun a => (a.1,
      (n.2.2 * a.2 + n.2.1 * (κ - n.1 * a.1)) / (n.2.1 ^ 2 + n.2.2 ^ 2),
      (n.2.2 * (κ - n.1 * a.1) - n.2.1 * a.2) / (n.2.1 ^ 2 + n.2.2 ^ 2)) with hσ
    have hσρ : ∀ i, ψ i = 0 → σ (ρ i) = (x i, H i, U i) := by
      intro i hi
      simp only [hψ, dot3, sub_eq_zero] at hi
      simp only [hσ, hρ]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show (n.2.2 * (n.2.2 * H i - n.2.1 * U i) + n.2.1 * (κ - n.1 * x i)) /
          (n.2.1 ^ 2 + n.2.2 ^ 2) = H i
        rw [div_eq_iff hN0]
        linear_combination (-n.2.1) * hi
      · show (n.2.2 * (κ - n.1 * x i) - n.2.1 * (n.2.2 * H i - n.2.1 * U i)) /
          (n.2.1 ^ 2 + n.2.2 ^ 2) = U i
        rw [div_eq_iff hN0]
        linear_combination (-n.2.2) * hi
    have hσaff : ∀ z₀ w : Pt, ∀ c : ℝ, σ (c • w + z₀) = σ z₀ + c • (σ (z₀ + w) - σ z₀) := by
      intro z₀ w c
      simp only [hσ]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]; ring
      · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
          Prod.snd_sub, smul_eq_mul]
        field_simp
        ring
      · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Prod.snd_sub, smul_eq_mul]
        field_simp
        ring
    -- the labels of the plane strictly on one side of `x p` form a small set
    have hsideBound : ∀ side : ℝ → Prop,
        (∀ a b θ : ℝ, side a → side b → 0 < θ → θ < 1 → side ((1 - θ) * a + θ * b)) →
        ¬ side (x p) →
        (S.filter (fun i => ψ i = 0 ∧ side (x i))).card ≤ B₀ * C := by
      intro side hconv hsp
      set Y := S.filter (fun i => ψ i = 0 ∧ side (x i)) with hY
      set Λ := Y.image ρ with hΛ
      have hrepex : ∀ a ∈ Λ, ∃ i ∈ Y, ρ i = a := fun a ha => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
        exact ⟨i, hi, rfl⟩
      choose! rep hrepY hrepρ using hrepex
      have hrepS : ∀ a ∈ Λ, rep a ∈ S := fun a ha => (Finset.mem_filter.1 (hrepY a ha)).1
      have hrepψ : ∀ a ∈ Λ, ψ (rep a) = 0 := fun a ha => (Finset.mem_filter.1 (hrepY a ha)).2.1
      have hrepside : ∀ a ∈ Λ, side (x (rep a)) :=
        fun a ha => (Finset.mem_filter.1 (hrepY a ha)).2.2
      have hrepx : ∀ a ∈ Λ, x (rep a) = a.1 := fun a ha => congrArg Prod.fst (hrepρ a ha)
      have hinj : Set.InjOn rep Λ := by
        intro a ha b hb hab
        rw [← hrepρ a ha, ← hrepρ b hb, hab]
      have hΛcard : Λ.card < C := by
        by_contra hge
        rw [not_lt] at hge
        apply h.adm.2.2
        refine hasClique_of_model hC Λ (SimpleGraph.fromRel (fun a b : Pt => a.1 = b.1)) rep
          hge ?_ ?_ hpP ?_ ?_ hinj ?_ ?_
        · -- the model has at most `3 B₀` points on a line
          intro Z hZΛ hZcol
          rw [collinear_iff_exists_forall_eq_smul_vadd] at hZcol
          obtain ⟨z₀, w, hzw⟩ := hZcol
          have himg := h.line3_bound (σ z₀) (σ (z₀ + w) - σ z₀) (Z.image rep)
            (by
              intro i hi
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
              exact hrepS a (hZΛ ha))
            (by
              intro i hi
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
              obtain ⟨c, hc⟩ := hzw a (Finset.mem_coe.2 ha)
              refine ⟨c, ?_⟩
              rw [← hσρ (rep a) (hrepψ a (hZΛ ha)), hrepρ a (hZΛ ha), hc, vadd_eq_add, hσaff])
          rwa [Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hZΛ))] at himg
        · -- equal abscissas: degree at most `B₀`
          apply degBound_fromRel_eq Prod.fst B₀
          intro a ha T' hT'Λ hT'
          have hc := h.card_le_of_const_x (T := T'.image rep) (c := a.1)
            (by
              intro i hi
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
              exact hrepS b (hT'Λ hb))
            (by
              intro j hj
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
              rw [hrepx b (hT'Λ hb)]
              exact hT' b hb)
          rwa [Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hT'Λ))] at hc
        · intro a ha
          exact h.mem_P (hrepS a ha)
        · intro a ha hap
          apply hψp
          rw [← hap]
          exact hrepψ a ha
        · -- visible model pairs with distinct abscissas are surviving pairs
          intro a ha b hb hab hvis hndel
          have hxab : x (rep a) ≠ x (rep b) := by
            rw [hrepx a ha, hrepx b hb]
            intro he
            exact hndel ((SimpleGraph.fromRel_adj _ a b).2 ⟨hab, Or.inl he⟩)
          have hv : Visible P (rep a) (rep b) := by
            intro s hsP hsseg
            obtain ⟨θ, h0, h1, hxs, hHs, hUs⟩ :=
              h.open3' (hrepS a ha) (hrepS b hb) hxab hsP hsseg
            have hsS := h.mem_S_of_blocker (hrepS a ha) (hrepS b hb) hsP hsseg
            have hψs : ψ s = 0 := by
              rw [hψcomb _ _ _ θ hxs hHs hUs, hrepψ a ha, hrepψ b hb]; ring
            have hsY : s ∈ Y := Finset.mem_filter.2 ⟨hsS, hψs, by
              rw [hxs]; exact hconv _ _ _ (hrepside a ha) (hrepside b hb) h0 h1⟩
            have hρs : ρ s ∈ Λ := Finset.mem_image_of_mem ρ hsY
            apply hvis (ρ s) hρs
            apply mem_openSegment2_of θ h0 h1
            rw [← hrepρ a ha, ← hrepρ b hb]
            simp only [hρ]
            refine Prod.ext ?_ ?_
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
              exact hxs
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
              rw [hHs, hUs]; ring
          exact ⟨hv, h.nodel _ (hrepS a ha) _ (hrepS b hb) hxab hv⟩
        · intro a ha
          exact hsurv (rep a) (hrepS a ha) (hrepψ a ha)
            (fun he => hsp (he ▸ hrepside a ha))
      have hfib : Y.card ≤ B₀ * Λ.card := by
        apply Finset.card_le_mul_card_image
        intro a _
        apply h.card_le_of_const_x
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) (c := a.1)
        intro j hj
        obtain ⟨-, hj'⟩ := Finset.mem_filter.1 hj
        rw [← hj']
      exact hfib.trans (Nat.mul_le_mul_left B₀ hΛcard.le)
    have hY1 := hsideBound (fun a => a < x p)
      (fun a b θ ha hb h0 h1 => by
        nlinarith [mul_lt_mul_of_pos_left ha (sub_pos.2 h1), mul_lt_mul_of_pos_left hb h0])
      (lt_irrefl _)
    have hY2 := hsideBound (fun a => x p < a)
      (fun a b θ ha hb h0 h1 => by
        nlinarith [mul_lt_mul_of_pos_left ha (sub_pos.2 h1), mul_lt_mul_of_pos_left hb h0])
      (lt_irrefl _)
    have hEq : (S.filter (fun i => x i = x p)).card ≤ B₀ :=
      h.card_le_of_const_x (Finset.filter_subset _ _) (fun j hj => (Finset.mem_filter.1 hj).2)
    have hTsub : T ⊆ (S.filter (fun i => ψ i = 0 ∧ x i < x p)) ∪
        (S.filter (fun i => ψ i = 0 ∧ x p < x i)) ∪ S.filter (fun i => x i = x p) := by
      intro i hi
      have hiS := hT hi
      have hψi : ψ i = 0 := sub_eq_zero.2 (hTpl i hi)
      rcases lt_trichotomy (x i) (x p) with hlt | heq | hgt
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hiS, hψi, hlt⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hiS, heq⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hiS, hψi, hgt⟩))
    have hc1 := Finset.card_le_card hTsub
    have hc2 := Finset.card_union_le ((S.filter (fun i => ψ i = 0 ∧ x i < x p)) ∪
        (S.filter (fun i => ψ i = 0 ∧ x p < x i))) (S.filter (fun i => x i = x p))
    have hc3 := Finset.card_union_le (S.filter (fun i => ψ i = 0 ∧ x i < x p))
        (S.filter (fun i => ψ i = 0 ∧ x p < x i))
    have h2BC : 2 * B₀ * C = B₀ * C + B₀ * C := by ring
    omega

/-! ### Step 3: projecting from a label of least abscissa -/

/-- Under the hypotheses of Lemma 3.1, a sufficiently large lift does not span `ℝ³`. -/
theorem not_spatial (h : LiftHyp L t Δ B₀ P Del S x H U) {C F : ℕ}
    (hC : ThmBound (3 * B₀) t B₀ C) (hF : ThmBound (B₀ + 2 * B₀ * C) t B₀ F)
    (hm : B₀ + 3 * B₀ * F ≤ S.card) :
    ∃ n : Pt3, n ≠ 0 ∧ ∃ κ : ℝ, ∀ i ∈ S, dot3 n (x i, H i, U i) = κ := by
  classical
  by_contra hsp
  push Not at hsp
  -- `S` is nonempty
  have hSne : S.Nonempty := by
    obtain ⟨i, hi, -⟩ := hsp (1, 0, 0) (by simp) 0
    exact ⟨i, hi⟩
  -- a label of least abscissa
  obtain ⟨p, hpS, hpmin⟩ := Finset.exists_min_image S x hSne
  have hpP := h.mem_P hpS
  set Sp := S.filter (fun i => x p < x i) with hSp
  have hSpcard : S.card ≤ Sp.card + B₀ := by
    have hsub : S ⊆ Sp ∪ S.filter (fun i => x i = x p) := by
      intro i hi
      rcases eq_or_lt_of_le (hpmin i hi) with he | hlt
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, he.symm⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hi, hlt⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le Sp (S.filter (fun i => x i = x p))
    have h3 : (S.filter (fun i => x i = x p)).card ≤ B₀ :=
      h.card_le_of_const_x (Finset.filter_subset _ _) (fun j hj => (Finset.mem_filter.1 hj).2)
    omega
  -- the central projection from `p` (slopes of the ray from `p`)
  set π : Pt → Pt := fun i => ((H i - H p) / (x i - x p), (U i - U p) / (x i - x p)) with hπ
  have hlift : ∀ i, x p < x i →
      ((x i, H i, U i) : Pt3) = ((x p, H p, U p) : Pt3) + (x i - x p) • ((1, π i) : Pt3) := by
    intro i hi
    have hne : x i - x p ≠ 0 := ne_of_gt (sub_pos.2 hi)
    simp only [hπ]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      field_simp; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp; ring
  set Λ := Sp.image π with hΛ
  -- representatives: on each ray, a label nearest to `p` (least abscissa)
  have hrepex : ∀ a ∈ Λ, ∃ i ∈ Sp.filter (fun j => π j = a),
      ∀ j ∈ Sp.filter (fun j => π j = a), x i ≤ x j := by
    intro a ha
    apply Finset.exists_min_image
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨i, Finset.mem_filter.2 ⟨hi, rfl⟩⟩
  choose! rep hrepF hrepmin using hrepex
  have hrepSp : ∀ a ∈ Λ, rep a ∈ Sp := fun a ha => (Finset.mem_filter.1 (hrepF a ha)).1
  have hrepS : ∀ a ∈ Λ, rep a ∈ S := fun a ha => (Finset.mem_filter.1 (hrepSp a ha)).1
  have hrepx : ∀ a ∈ Λ, x p < x (rep a) := fun a ha => (Finset.mem_filter.1 (hrepSp a ha)).2
  have hrepπ : ∀ a ∈ Λ, π (rep a) = a := fun a ha => (Finset.mem_filter.1 (hrepF a ha)).2
  have hinj : Set.InjOn rep Λ := by
    intro a ha b hb hab
    rw [← hrepπ a ha, ← hrepπ b hb, hab]
  -- `Λ` is small
  have hΛcard : Λ.card < F := by
    by_contra hge
    rw [not_lt] at hge
    apply h.adm.2.2
    refine hasClique_of_model hF Λ (SimpleGraph.fromRel (fun a b : Pt => x (rep a) = x (rep b)))
      rep hge ?_ ?_ hpP ?_ ?_ hinj ?_ ?_
    · -- a line of the projection plane spans a plane with `p`
      intro Z hZΛ hZcol
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hZcol
      obtain ⟨z₀, w, hzw⟩ := hZcol
      set w' : Pt := if w = 0 then (1, 0) else w with hw'
      have hw'0 : w' ≠ 0 := by
        by_cases hw0 : w = 0
        · simp [hw', hw0]
        · simp [hw', hw0]
      have hzw' : ∀ a ∈ Z, ∃ c : ℝ, a = c • w' + z₀ := by
        intro a ha
        obtain ⟨c, hc⟩ := hzw a (Finset.mem_coe.2 ha)
        by_cases hw0 : w = 0
        · exact ⟨0, by rw [hc, hw0]; simp⟩
        · exact ⟨c, by simp [hc, hw', hw0, vadd_eq_add]⟩
      set nn : Pt3 := (det2 z₀ w', -w'.2, w'.1) with hnn
      have hnn0 : nn ≠ 0 := by
        intro h0
        apply hw'0
        have h2 := congrArg (fun y : Pt3 => y.2.1) h0
        have h3 := congrArg (fun y : Pt3 => y.2.2) h0
        simp only [hnn] at h2 h3
        exact Prod.ext h3 (by simpa using h2)
      have hplane := h.plane_bound hC nn (dot3 nn (x p, H p, U p))
        (hsp nn hnn0 _) (Z.image rep)
        (by
          intro i hi
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
          exact hrepS a (hZΛ ha))
        (by
          intro i hi
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
          obtain ⟨c, hc⟩ := hzw' a ha
          rw [hlift (rep a) (hrepx a (hZΛ ha)), hrepπ a (hZΛ ha), hc]
          simp only [dot3, hnn, det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul]
          ring)
      rwa [Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hZΛ))] at hplane
    · -- equal abscissas of representatives: degree at most `B₀`
      apply degBound_fromRel_eq (fun a => x (rep a)) B₀
      intro a ha T' hT'Λ hT'
      have hc := h.card_le_of_const_x (T := T'.image rep) (c := x (rep a))
        (by
          intro i hi
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
          exact hrepS b (hT'Λ hb))
        (by
          intro j hj
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
          exact hT' b hb)
      rwa [Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hT'Λ))] at hc
    · intro a ha
      exact h.mem_P (hrepS a ha)
    · intro a ha hap
      have := hrepx a ha
      rw [hap] at this
      exact lt_irrefl _ this
    · -- visible projected pairs with distinct abscissas are surviving pairs
      intro a ha b hb hab hvis hndel
      have hxab : x (rep a) ≠ x (rep b) := by
        intro he
        exact hndel ((SimpleGraph.fromRel_adj _ a b).2 ⟨hab, Or.inl he⟩)
      have hv : Visible P (rep a) (rep b) := by
        intro s hsP hsseg
        obtain ⟨θ, h0, h1, hxs, hHs, hUs⟩ :=
          h.open3' (hrepS a ha) (hrepS b hb) hxab hsP hsseg
        have hsS := h.mem_S_of_blocker (hrepS a ha) (hrepS b hb) hsP hsseg
        have hda := sub_pos.2 (hrepx a ha)
        have hdb := sub_pos.2 (hrepx b hb)
        have hds : 0 < x s - x p := by
          rw [hxs]; nlinarith [mul_pos (sub_pos.2 h1) hda, mul_pos h0 hdb]
        have hsSp : s ∈ Sp := Finset.mem_filter.2 ⟨hsS, sub_pos.1 hds⟩
        have hπs : π s ∈ Λ := Finset.mem_image_of_mem π hsSp
        apply hvis (π s) hπs
        set μ := θ * (x (rep b) - x p) / (x s - x p) with hμ
        have hμ0 : 0 < μ := div_pos (mul_pos h0 hdb) hds
        have hμ1 : μ < 1 := by
          rw [hμ, div_lt_one hds, hxs]
          nlinarith [mul_pos (sub_pos.2 h1) hda]
        apply mem_openSegment2_of μ hμ0 hμ1
        rw [← hrepπ a ha, ← hrepπ b hb]
        have hdsne := ne_of_gt hds
        have hdane := ne_of_gt hda
        have hdbne := ne_of_gt hdb
        simp only [hπ, hμ]
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          rw [hHs]
          field_simp
          rw [hxs]
          ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          rw [hUs]
          field_simp
          rw [hxs]
          ring
      exact ⟨hv, h.nodel _ (hrepS a ha) _ (hrepS b hb) hxab hv⟩
    · -- each representative has a surviving edge to `p`
      intro a ha
      have hxa := hrepx a ha
      have hv : Visible P p (rep a) := by
        intro s hsP hsseg
        obtain ⟨θ, h0, h1, hxs, hHs, hUs⟩ :=
          h.open3' hpS (hrepS a ha) (ne_of_lt hxa) hsP hsseg
        have hsS := h.mem_S_of_blocker hpS (hrepS a ha) hsP hsseg
        have hda := sub_pos.2 hxa
        have hds : x s - x p = θ * (x (rep a) - x p) := by rw [hxs]; ring
        have hdspos : 0 < x s - x p := by rw [hds]; exact mul_pos h0 hda
        have hsSp : s ∈ Sp := Finset.mem_filter.2 ⟨hsS, sub_pos.1 hdspos⟩
        have hπs : π s = a := by
          rw [← hrepπ a ha]
          have hdane := ne_of_gt hda
          have h0ne := ne_of_gt h0
          simp only [hπ]
          refine Prod.ext ?_ ?_
          · simp only
            rw [hds, hHs]
            field_simp
            ring
          · simp only
            rw [hds, hUs]
            field_simp
            ring
        have := hrepmin a ha s (Finset.mem_filter.2 ⟨hsSp, hπs⟩)
        rw [hxs] at this
        nlinarith [mul_pos (sub_pos.2 h1) hda]
      exact ⟨hv, h.nodel p hpS (rep a) (hrepS a ha) (ne_of_lt hxa) hv⟩
  -- counting
  have hfib : Sp.card ≤ 3 * B₀ * Λ.card := by
    apply Finset.card_le_mul_card_image
    intro a _
    apply h.line3_bound ((x p, H p, U p) : Pt3) ((1, a) : Pt3) _
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    intro i hi
    obtain ⟨hiSp, hia⟩ := Finset.mem_filter.1 hi
    refine ⟨x i - x p, ?_⟩
    rw [hlift i (Finset.mem_filter.1 hiSp).2, hia]
  have hpS' : 1 ≤ S.card := Finset.card_pos.2 ⟨p, hpS⟩
  rcases Nat.eq_zero_or_pos B₀ with hB | hB
  · subst hB
    simp only [Nat.mul_zero, Nat.zero_mul] at hfib
    omega
  · have h1 : 3 * B₀ * Λ.card + 3 * B₀ ≤ 3 * B₀ * F := by
      have := Nat.mul_le_mul_left (3 * B₀) hΛcard
      rw [Nat.mul_succ] at this
      exact this
    omega

/-- **Conclusion of Lemma 3.1** for a given configuration. -/
theorem coplanar (h : LiftHyp L t Δ B₀ P Del S x H U) {C F : ℕ}
    (hC : ThmBound (3 * B₀) t B₀ C) (hF : ThmBound (B₀ + 2 * B₀ * C) t B₀ F)
    (hm : B₀ + 3 * B₀ * F ≤ S.card) :
    ∃ a b c : ℝ, ∀ i ∈ S, U i = a + b * x i + c * H i := by
  obtain ⟨n, hn, κ, hplane⟩ := h.not_spatial hC hF hm
  have hn3 : n.2.2 ≠ 0 := by
    intro hn3
    apply h.noncol
    have hSne : S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      apply h.noncol
      rw [hS, Finset.coe_empty, Set.image_empty]
      exact collinear_empty ℝ (ℝ × ℝ)
    obtain ⟨i₀, hi₀⟩ := hSne
    have hv : ((-n.2.1, n.1) : Pt) ≠ 0 := by
      intro h0
      apply hn
      have h1 := congrArg Prod.fst h0
      have h2 := congrArg Prod.snd h0
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
      exact Prod.ext h2 (Prod.ext h1 hn3)
    apply collinear_of_det2 (s := (fun i => ((x i, H i) : ℝ × ℝ)) '' (S : Set Pt))
      (p := (x i₀, H i₀)) (v := (-n.2.1, n.1)) (Set.mem_image_of_mem _ (Finset.mem_coe.2 hi₀)) hv
    rintro _ ⟨i, hi, rfl⟩
    have e1 := hplane i hi
    have e2 := hplane i₀ hi₀
    simp only [dot3, hn3, zero_mul, add_zero] at e1 e2
    unfold det2
    simp only [Prod.fst_sub, Prod.snd_sub]
    linear_combination (-1 : ℝ) * e1 + e2
  refine ⟨κ / n.2.2, -n.1 / n.2.2, -n.2.1 / n.2.2, fun i hi => ?_⟩
  have e := hplane i hi
  simp only [dot3] at e
  field_simp
  linear_combination e

end LiftHyp

/-- **Lemma 3.1 (coplanarity of a finite lift).**  Assume the inductive hypothesis `Pred t`.
For every `B₀` there is a threshold `m₀`, depending only on `t`, `B₀` and the thresholds
supplied by `Pred t`, such that whenever the hypotheses `LiftHyp` hold for a set `S` of at
least `m₀` labels, the lifted labels lie on a plane `U = a + b x + c H`. -/
theorem lemma_3_1 {t : ℕ} (hpred : Pred t) (L Δ B₀ : ℕ) :
    ∃ m₀ : ℕ, ∀ (P : Finset Pt) (Del : SimpleGraph Pt) (S : Finset Pt) (x H U : Pt → ℝ),
      LiftHyp L t Δ B₀ P Del S x H U → m₀ ≤ S.card →
      ∃ a b c : ℝ, ∀ i ∈ S, U i = a + b * x i + c * H i := by
  obtain ⟨C, hC⟩ := hpred (3 * B₀) B₀
  obtain ⟨F, hF⟩ := hpred (B₀ + 2 * B₀ * C) B₀
  exact ⟨B₀ + 3 * B₀ * F, fun P Del S x H U h hm => h.coplanar hC hF hm⟩

end BLBC
