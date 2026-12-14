import Submission.Determinant
import Submission.Reduction
import Submission.Overlap
import BLBC.Section7.Containment
import BLBC.Section7.Area

/-!
# Finite-field reduction and projective normalization

The first sweep uses the nonrigid configurations supplied by Lemma 3.3.
-/

-- BLBC/Lemma22/Windows.lean
namespace BLBC
open Classical
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable {P : Finset Pt}

theorem submitted_all_windows {L m : ℕ} (hL : LineBound P L) (hm : 4 * L < m) (hm2 : 2 ≤ m)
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
      have := Submission.overlap hL hj hss hx
      omega
    · intro hs j hj
      refine hG s' j s j hj hj (hs j hj) ?_
      have := Submission.overlap hL hj hss hx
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

end
end BLBC

-- BLBC/Lemma22/Main.lean
namespace BLBC
open Matrix Classical
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable (k : ℕ)

lemma submitted_Gens_finite : (Gens k).Finite := by
  have hN : (Nset k).Finite := Submission.finite_normalized k
  have h1 : {x | ∃ N ∈ Nset k, ∃ l i, x = N l i}.Finite := by
    refine Set.Finite.subset ((hN.prod (Set.finite_univ (α := Lab k × Fin 3))).image
      fun x => x.1 x.2.1 x.2.2) ?_
    rintro x ⟨N, hN, l, i, rfl⟩; exact ⟨(N, l, i), ⟨hN, trivial⟩, rfl⟩
  have h2 : {x | ∃ N ∈ Nset k, ∃ l l' i j, x = (minor (N l) (N l') i j)⁻¹}.Finite := by
    refine Set.Finite.subset ((hN.prod (Set.finite_univ (α := Lab k × Lab k × Fin 3 × Fin 3))).image
      fun x => (minor (x.1 x.2.1) (x.1 x.2.2.1) x.2.2.2.1 x.2.2.2.2)⁻¹) ?_
    rintro x ⟨N, hN, l, l', i, j, rfl⟩; exact ⟨(N, l, l', i, j), ⟨hN, trivial⟩, rfl⟩
  have h3 : {x | ∃ N ∈ Nset k, ∃ N' ∈ Nset k, ∃ g g' : Fin 4 → Lab k, ∃ i j,
      x = trans (N ∘ g) (N' ∘ g') i j}.Finite := by
    refine Set.Finite.subset (((hN.prod hN).prod
      (Set.finite_univ (α := (Fin 4 → Lab k) × (Fin 4 → Lab k) × Fin 3 × Fin 3))).image
      fun x => trans (x.1.1 ∘ x.2.1) (x.1.2 ∘ x.2.2.1) x.2.2.2.1 x.2.2.2.2) ?_
    rintro x ⟨N, hN, N', hN', g, g', i, j, rfl⟩
    exact ⟨((N, N'), g, g', i, j), ⟨⟨hN, hN'⟩, trivial⟩, rfl⟩
  have h4 : {x | ∃ N ∈ Nset k, ∃ N' ∈ Nset k, ∃ g g' : Fin 4 → Lab k,
      x = (trans (N ∘ g) (N' ∘ g')).det⁻¹}.Finite := by
    refine Set.Finite.subset (((hN.prod hN).prod
      (Set.finite_univ (α := (Fin 4 → Lab k) × (Fin 4 → Lab k)))).image
      fun x => (trans (x.1.1 ∘ x.2.1) (x.1.2 ∘ x.2.2)).det⁻¹) ?_
    rintro x ⟨N, hN, N', hN', g, g', rfl⟩
    exact ⟨((N, N'), g, g'), ⟨⟨hN, hN'⟩, trivial⟩, rfl⟩
  exact ((h1.union h2).union h3).union h4

theorem submitted_bounded_of_rigid_windows (L k : ℕ) (hk : 4 * L < k + 4) :
    ∃ B : ℕ, ∀ P : Finset Pt, LineBound P L →
      (∀ W, ConvexRestriction P W → W.card = k + 4 → Rigid W) → P.card ≤ B := by
  -- Gens contains the inverses of the required nonzero minors and determinants.
  obtain ⟨F, _, _, φ, _⟩ := Submission.lemma_3_2 (Gens k) (submitted_Gens_finite k)
    ∅ Set.finite_empty (by simp)
  refine ⟨max (k + 4) (Nat.card (Projectivization F (Fin 3 → F))), fun P hL hrig => ?_⟩
  by_contra hbig
  rw [not_le, max_lt_iff] at hbig
  obtain ⟨hmn, hbig⟩ := hbig
  have h3 : 3 * L < k + 4 := by omega
  have hwin : ∀ s j, j + (k + 4) ≤ P.card → ∀ c : LabCfg k, c.img = win P s (k + 4) j →
      Rigid c.img := by
    intro s j hj c hc
    rw [hc]
    exact hrig _ (win_convexRestriction hj (by omega)) (card_win hj)
  set s₀ : ℝ := if h : (events P).Nonempty then (events P).min' h - 1 else 0 with hs₀def
  have hs₀ : ∀ e ∈ events P, s₀ < e := by
    intro e he
    rw [hs₀def, dite_eq_left_of_eq_true (eq_true ⟨e, he⟩)]
    have := Finset.min'_le _ e he
    linarith
  obtain ⟨c₀, hc₀⟩ := exists_labCfg (k := k) (W := win P s₀ (k + 4) 0) hL
    (Finset.filter_subset _ _) (card_win (by omega)) h3
  set G : Finset Pt → Prop := fun W => ∀ c : LabCfg k, c.img = W → GoodL c₀ c
  have hG0 : G (win P s₀ (k + 4) 0) := by
    intro c hc
    refine goodL_trans hL (hwin s₀ 0 (by omega) c₀ hc₀) (hwin s₀ 0 (by omega) c hc)
      (by rw [hc₀]; exact Finset.filter_subset _ _) ?_ (goodL_self c₀)
    rw [hc₀, hc, Finset.inter_self, card_win (by omega)]
    exact h3
  have hGstep : ∀ s j s' j', j + (k + 4) ≤ P.card → j' + (k + 4) ≤ P.card →
      G (win P s (k + 4) j) → 3 * L < (win P s (k + 4) j ∩ win P s' (k + 4) j').card →
      G (win P s' (k + 4) j') := by
    intro s j s' j' hj hj' hGW hov c' hc'
    obtain ⟨c, hc⟩ := exists_labCfg (k := k) (W := win P s (k + 4) j) hL
      (Finset.filter_subset _ _) (card_win hj) h3
    exact goodL_trans hL (hwin s j hj c hc) (hwin s' j' hj' c' hc')
      (by rw [hc]; exact Finset.filter_subset _ _) (by rw [hc, hc']; exact hov) (hGW c hc)
  have hall := submitted_all_windows hL (by omega) (by omega) G hGstep s₀ hs₀ hG0
  -- representatives
  let Rep : Pt → Projectivization F (Fin 3 → F) → Prop := fun p x =>
    ∃ (c : LabCfg k) (hc : Rigid c.img) (l : Lab k) (A : Matrix (Fin 3) (Fin 3) (RR k))
      (hA : IsUnit A.det), (∃ lam : ℝ, lam ≠ 0 ∧ c₀.M * c.M⁻¹ = lam • A.map (ιR k)) ∧
      c.pt l = p ∧ x = Projectivization.mk F (redv φ c hc l A) (redv_ne_zero φ c hc l hA)
  have hwin_rep : ∀ s j, j + (k + 4) ≤ P.card → ∀ p ∈ win P s (k + 4) j,
      ∃ (c : LabCfg k) (hc : Rigid c.img) (l : Lab k) (A : Matrix (Fin 3) (Fin 3) (RR k))
        (hA : IsUnit A.det), (∃ lam : ℝ, lam ≠ 0 ∧ c₀.M * c.M⁻¹ = lam • A.map (ιR k)) ∧
        c.pt l = p ∧ c.img = win P s (k + 4) j := by
    intro s j hj p hp
    obtain ⟨c, hc⟩ := exists_labCfg (k := k) (W := win P s (k + 4) j) hL
      (Finset.filter_subset _ _) (card_win hj) h3
    obtain ⟨A, hA, lam, hlam, e⟩ := hall s j hj c hc
    rw [← hc] at hp
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hp
    exact ⟨c, hwin s j hj c hc, l, A, hA, ⟨lam, hlam, e⟩, hl, hc⟩
  have hex : ∀ p ∈ P, ∃ x, Rep p x := by
    intro p hp
    obtain ⟨s, j, hj, hp1, -⟩ := exists_win_pair hL (by omega) (by omega) hmn.le hp hp
    obtain ⟨c, hc, l, A, hA, hlam, hl, -⟩ := hwin_rep s j hj p hp1
    exact ⟨_, c, hc, l, A, hA, hlam, hl, rfl⟩
  have huniq : ∀ p x y, Rep p x → Rep p y → x = y := by
    rintro p x y ⟨c₁, h₁, l₁, A₁, hA₁, ⟨lam₁, hlam₁, e₁⟩, hl₁, rfl⟩
      ⟨c₂, h₂, l₂, A₂, hA₂, ⟨lam₂, hlam₂, e₂⟩, hl₂, rfl⟩
    obtain ⟨ν, hν⟩ := rep_eq h₁ h₂ (hl₁.trans hl₂.symm) hA₁ hlam₁ hlam₂ e₁ e₂
    symm
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨φ ν, ?_⟩
    funext i
    simp only [redv, hν, Pi.smul_apply, smul_eq_mul, map_mul]
  let red : P → Projectivization F (Fin 3 → F) := fun p => (hex p p.2).choose
  have hred : ∀ p : P, Rep p (red p) := fun p => (hex p p.2).choose_spec
  have hinj : Function.Injective red := by
    intro p q hpq
    by_contra hne
    have hne' : (p : Pt) ≠ q := fun h => hne (Subtype.ext h)
    obtain ⟨s, j, hj, hp1, hq1⟩ := exists_win_pair hL (by omega) (by omega) hmn.le p.2 q.2
    obtain ⟨c, hc, lp, A, hA, hlam, hlp, himg⟩ := hwin_rep s j hj p hp1
    rw [← himg] at hq1
    obtain ⟨lq, -, hlq⟩ := Finset.mem_image.1 hq1
    have hp' := huniq _ _ _ (hred p) ⟨c, hc, lp, A, hA, hlam, hlp, rfl⟩
    have hq' := huniq _ _ _ (hred q) ⟨c, hc, lq, A, hA, hlam, hlq, rfl⟩
    rw [hp', hq', Projectivization.mk_eq_mk_iff'] at hpq
    obtain ⟨a, ha⟩ := hpq
    have hll : lp ≠ lq := fun h => hne' (by rw [← hlp, ← hlq, h])
    exact rep_ne φ hc hll hA a ha
  have hcard := Nat.card_le_card_of_injective red hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  omega

theorem submitted_lemma_3_3 (t L Δ : ℕ) : Lemma22Statement t L Δ := by
  intro hunb
  by_contra hnr
  simp only [UnboundedNonrigid, not_forall, not_exists, not_and, not_le] at hnr
  obtain ⟨N₀, hN₀⟩ := hnr
  set k := N₀ + 4 * L
  obtain ⟨B, hB⟩ := submitted_bounded_of_rigid_windows L k (by omega)
  obtain ⟨P, Del, hadm, hcard⟩ := hunb (B + 1)
  have hle := hB P hadm.1 fun W hW hWc => by
    by_contra hnrig
    have := hN₀ W Del (admissible_of_convexRestriction hadm hW) hnrig
    omega
  omega

end
end BLBC

-- BLBC/Section4/Main.lean
namespace BLBC.Sweep
open Classical Finset MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

theorem submitted_first_sweep {L t Δ B : ℕ} (hB : ThmBound L t Δ B) (hb : 0 < B)
    (hu : UnboundedNonrigid L t Δ) :
    ∃ (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (w : ℕ → Pt → Pt)
      (μ η : FiniteMeasure PairMark) (τ : FiniteMeasure TripleMark),
      (∀ n, Admissible L t Δ (A n) (D n)) ∧
      (∀ n, IsMotion (A n) (w n) ∧ ¬ IsProjectiveOn (A n) (w n)) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      Tendsto (fun n => M (A n)) atTop (𝓝 μ) ∧
      Tendsto (fun n => H (A n)) atTop (𝓝 η) ∧
      Tendsto (fun n => T (A n)) atTop (𝓝 τ) ∧
      τ.map ends = η ∧ (η : Measure PairMark) ≤ μ ∧
      (μ : Measure PairMark) ≤ (B:ℝ≥0) • (η : Measure PairMark) ∧
      (∀ b, (τ.map (adj b) : Measure PairMark) ≤ (L:ℝ≥0) • (μ : Measure PairMark)) ∧
      (μ.map ranks : Measure Pt) = volume.restrict triangle ∧
      (∀ᵐ p ∂(τ : Measure TripleMark), 0 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧
        p.2.2.1 < p.2.2.2 ∧ p.2.2.2 < 1) ∧
      ((μ : Measure PairMark).withDensity gapDensity).map Prod.fst = volume.restrict Ω ∧
      (μ : Measure PairMark).map Prod.fst ≪ volume.restrict Ω ∧
      (η : Measure PairMark).map Prod.fst ≪ volume.restrict Ω ∧
      (τ : Measure TripleMark).map Prod.fst ≪ volume.restrict Ω := by
  have hnr := hu
  unfold UnboundedNonrigid Rigid at hnr
  push Not at hnr
  choose A D ha hw hc using hnr
  choose w hw using hw
  obtain ⟨φ,μ,τ,hφ,hμ,hη,hτ⟩ := extract A
  have hn : Tendsto (fun n => (A (φ n)).card) atTop atTop :=
    tendsto_atTop_mono (fun n => hc (φ n)) hφ.tendsto_atTop
  have hl : ∀ n, LineBound (A (φ n)) L := fun n => (ha (φ n)).1
  obtain ⟨hle,hadj⟩ := limit_projections hl hμ hτ
  have hr := rank_marginal hn hμ
  have harea := area_identity hl hn hμ
  exact ⟨A ∘ φ,D ∘ φ,w ∘ φ,μ,τ.map ends,τ,fun n => ha (φ n),fun n => hw (φ n),
    hn,hμ,hη,hτ,rfl,hle,lemma_4_1 hB hb (D := D ∘ φ) (fun n => ha (φ n)) hn hμ hη,
    hadj,hr,strict_ae hr hadj,harea,spatial_ac hr harea rfl hle⟩

end
end BLBC.Sweep

-- BLBC/Section5/Main.lean
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset BoundedContinuousFunction
open scoped NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

theorem submitted_first_limit {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedNonrigid L t Δ)
    {ι : Type} [Countable ι] (f : ι → ℝ →ᵇ ℝ) (K : ι → ℝ≥0)
    (hf : ∀ i, LipschitzOnWith (K i) (f i) (Set.Icc 0 1)) :
    ∃ (B : ℕ) (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (w : ℕ → Pt → Pt)
      (μ : FiniteMeasure PairMark) (τ : FiniteMeasure TripleMark) (F : ι → C(Pt,ℝ)),
      0 < B ∧ ThmBound L t Δ B ∧
      (∀ n, Admissible L t Δ (A n) (D n)) ∧
      (∀ n, IsMotion (A n) (w n) ∧ ¬ IsProjectiveOn (A n) (w n)) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      Tendsto (fun n => M (A n)) atTop (𝓝 μ) ∧
      Tendsto (fun n => H (A n)) atTop (𝓝 (τ.map ends)) ∧
      Tendsto (fun n => T (A n)) atTop (𝓝 τ) ∧
      (μ.map ranks : Measure Pt) = volume.restrict triangle ∧
      Splits (μ : Measure PairMark) (pairAt μ) ∧ Splits (τ : Measure TripleMark) (sliceAt (τ : Measure TripleMark)) ∧
      (∀ i, LipschitzWith (‖f i‖₊ + 2*K i) (F i)) ∧
      (∀ i, ∀ S : Set Pt, IsCompact S → S ⊆ Ω →
        TendstoUniformlyOn (fun n => potential (A n) (f i)) (F i) atTop S) ∧
      ∀ᵐ q ∂area,
        (∀ᵐ p ∂pairAt μ q, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1) ∧
        (∫ p, p.2 - p.1 ∂pairAt μ q) = 1 ∧
        (∀ᵐ p ∂sliceAt (τ : Measure TripleMark) q, TripleOrder p) ∧
        (sliceAt (τ : Measure TripleMark) q).map outerRanks ≤ pairAt μ q ∧
        pairAt μ q ≤ (B:ℝ≥0) • (sliceAt (τ : Measure TripleMark) q).map outerRanks ∧
        (sliceAt (τ : Measure TripleMark) q).map leftRanks ≤ (L:ℝ≥0) • pairAt μ q ∧
        (sliceAt (τ : Measure TripleMark) q).map rightRanks ≤ (L:ℝ≥0) • pairAt μ q ∧
        (∀ i, DifferentiableAt ℝ (F i) q ∧
          partials (F i) q = vectorIntegral (derivative (pairAt μ q)) (f i)) ∧
        Rectangles (pairAt μ q) ∧
        (exterior (derivative (pairAt μ q))).restrict {p | p.1 < p.2} =
          (pairAt μ q).toSignedMeasure ∧
        NullSingletonClass (pairAt μ q).fst ∧ NullSingletonClass (pairAt μ q).snd ∧
        NullSingletonClass (rankDerivative (pairAt μ q)).variation ∧
        NoAtoms (rankDerivative (pairAt μ q)).variation := by
  obtain ⟨b,hb⟩ := hp L Δ
  have hB : ThmBound L t Δ (b+1) :=
    fun P G hc => hb P G (Nat.le_trans (Nat.le_succ _) hc)
  obtain ⟨A,D,w,μ,η,τ,ha,hw,hn,hm,hh,ht,rfl,hle,hlo,hadj,hr,_,harea,_,_,hac⟩ :=
    submitted_first_sweep hB (Nat.succ_pos _) hu
  have hL : ∀ n, LineBound (A n) L := fun n => (ha n).1
  obtain ⟨ψ,F,hψ,hF,hl,hd⟩ := lemma_5_1 hn hL hm f K hf
  have hφ := hψ.tendsto_atTop
  refine ⟨b+1,A ∘ ψ,D ∘ ψ,w ∘ ψ,μ,τ,F,Nat.succ_pos _,hB,fun n => ha (ψ n),
    fun n => hw (ψ n),hn.comp hφ,hm.comp hφ,hh.comp hφ,ht.comp hφ,hr,
    pairAt_splits (ordered_ae hr) harea,sliceAt_splits (ρ := (τ : Measure TripleMark)) hac,
    hF,hl,?_⟩
  filter_upwards [conditional_projections hr harea hle hlo hadj,hd,
    lemma_5_2 hn hL hm hle hlo hadj] with q hq hdet hdiff
  obtain ⟨ho,hgap,ht',hsub,h0,h1,h2⟩ := hq
  exact ⟨ho,hgap,ht',hsub,h0,h1,h2,hdet.1,hdet.2.1,hdet.2.2,hdiff⟩

end
end BLBC.Sweep

-- BLBC/Section6/Selection.lean
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset BoundedContinuousFunction
open scoped NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

theorem submitted_select_typical_columns {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedNonrigid L t Δ)
    {ι : Type} [Countable ι] (f : ι → ℝ →ᵇ ℝ) (K : ι → ℝ≥0)
    (hf : ∀ i, LipschitzOnWith (K i) (f i) (Set.Icc 0 1)) :
    ∃ (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (w : ℕ → Pt → Pt)
      (F : ι → C(Pt,ℝ)) (q : Pt) (P : Measure Pt) (x z y : ℝ),
      (∀ n, Admissible L t Δ (A n) (D n)) ∧
      (∀ n, IsMotion (A n) (w n) ∧ ¬ IsProjectiveOn (A n) (w n)) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      (∀ i, ∀ S : Set Pt, IsCompact S → S ⊆ Ω →
        TendstoUniformlyOn (fun n => potential (A n) (f i)) (F i) atTop S) ∧
      q ∈ Ω ∧ IsFiniteMeasure P ∧ NullSingletonClass (rho P) ∧
      (∀ i, DifferentiableAt ℝ (F i) q ∧
        partials (F i) q = vectorIntegral (derivative P) (f i)) ∧
      (∀ᵐ r ∂rho P, Typical P r) ∧ ColumnRanks P x z y ∧ IsFiniteMeasure (diagonalLaw P x z y) ∧
      diagonalLaw P x z y ≠ 0 ∧
      NullSingletonClass (((rho P).restrict (Set.Ioo x y)).map (horizontal P x z y)) ∧
      NullSingletonClass ((diagonalLaw P x z y).map (horizontal P x z y)) := by
  have hnz := area_ne
  obtain ⟨B,A,D,w,μ,τ,F,_,_,ha,hw,hn,_,_,_,_,_,_,_,hl,hlim⟩ := submitted_first_limit hp hu f K hf
  have hΩ : ∀ᵐ q ∂area, q ∈ Ω := ae_restrict_mem omega_open.measurableSet
  obtain ⟨q,hq,ho,hgap,ht,hle,h0,h1,h2,hd,hr,_,_,_,hρ,_⟩ := (hΩ.and hlim).exists
  obtain ⟨x,z,y,hc⟩ := choose_columns hr ho hgap ht hle h0 h1 h2
  exact ⟨A,D,w,F,q,pairAt μ q,x,z,y,ha,hw,hn,hl,hq,inferInstance,hρ,hd,typical_ae hr ho,hc,
    hc.finite_diagonal,hc.diagonal_ne hr ho,hc.diffuse hr ho ht h0 h1 h2⟩

end
end BLBC.Sweep

-- BLBC/Section6/OrderedCuts.lean
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

theorem submitted_ordered_cuts {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedNonrigid L t Δ) :
    ∃ (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (w : ℕ → Pt → Pt)
      (P : Measure Pt) (x z y : ℝ) (ε : ℕ → ℝ) (l : CutFamily),
      (∀ n, Admissible L t Δ (A n) (D n)) ∧
      (∀ n, IsMotion (A n) (w n) ∧ ¬ IsProjectiveOn (A n) (w n)) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      IsFiniteMeasure P ∧ NullSingletonClass (rho P) ∧ (∀ᵐ r ∂rho P, Typical P r) ∧
      ColumnRanks P x z y ∧ IsFiniteMeasure (diagonalLaw P x z y) ∧
      diagonalLaw P x z y ≠ 0 ∧
      NullSingletonClass ((diagonalLaw P x z y).map (horizontal P x z y)) ∧
      Tendsto ε atTop (𝓝[>] 0) ∧ Tendsto (fun j => (A j).card * ε j) atTop atTop ∧
      (∀ j k, avoids (A j) (l j k)) ∧ CutLimits A l ε P x z y ∧ Respects A l P x z y := by
  obtain ⟨A,D,w,F,q,P,x,z,y,ha,hw,hn,hl,hq,hp',hρ,hd,ht,hc,hf,hne,_,hξ⟩ :=
    submitted_select_typical_columns hp hu (augment probe) (augmentK probeK)
      (augment_lip (fun i => (probe_lip i).lipschitzOnWith))
  obtain ⟨ε,φ,l,hφ,hε,hs,hav,hg⟩ := witness_sequence hn (fun n => (ha n).1) hq
    (move P x z y) (augment probe) F hl (fun i => (hd i).1)
  have hlim : CutLimits (A ∘ φ) l ε P x z y := by
    intro i a b
    have e : partials (F (.inl i)) q = vectorIntegral (derivative P) (probe i) := (hd (.inl i)).2
    rw [← e]
    exact hg (.inl i) a b
  refine ⟨A ∘ φ,D ∘ φ,w ∘ φ,P,x,z,y,ε,l,fun n => ha _,fun n => hw _,hn.comp hφ.tendsto_atTop,
    hp',hρ,ht,hc,hf,hne,hξ,hε,hs,hav,hlim,?_⟩
  intro r hr a b h
  apply compare_near hr _ hs (fun i => hlim i a b)
  simp only [dot,Prod.fst_sub,Prod.snd_sub] at h ⊢
  linarith only [h]

end
end BLBC.Sweep

-- BLBC/Section6/Main.lean
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set Finset
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

theorem submitted_projective_normalization {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedNonrigid L t Δ) :
    ∃ (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (w : ℕ → Pt → Pt)
      (ξ : Measure ℝ) (ν : ProbabilityMeasure Pt),
      (∀ n, Admissible L t Δ (A n) (D n)) ∧
      (∀ n, IsMotion (A n) (w n) ∧ ¬ IsProjectiveOn (A n) (w n)) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      (∀ n, ∀ p ∈ A n, p ∈ square) ∧ (∀ n, InjOn Prod.fst (A n : Set Pt)) ∧
      IsProbabilityMeasure ξ ∧ NullSingletonClass ξ ∧ (∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) ∧
      (ν : Measure Pt) = ξ.prod unitVolume ∧
      Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν) := by
  obtain ⟨A,D,w,P,x,z,y,ε,l,had,hw,hn,_,hρ,htyp,hc,hf,hne,hd,_,hs,_,ht,hr⟩ := submitted_ordered_cuts hp hu
  obtain ⟨a,b,ha,hb,hpos⟩ := inner_interval hc hne
  have hsize := (retain_size hn hc hr ht hs (Icc_subset_Ioo ha hb) hpos).2
  let Q := fun n => retain (A n) (l n) (Icc a b)
  let B := fun n => fitted (A n) (l n) x z y a b
  let g := fun n => mark (A n) (l n) x z y
  have hcompact : ∀ᶠ n in atTop, (Q n).Nonempty ∧
      ∀ p ∈ Q n, g n p ∈ Icc (0:ℝ) 1 ×ˢ square := by
    filter_upwards [hsize.eventually (eventually_gt_atTop 0),fit_square hn hc hr ha hb]
      with n hn' hh
    refine ⟨card_pos.mp hn',fun p h => ?_⟩
    have hm := (mem_band.mp h).1
    exact ⟨⟨(R_pos hm).le,R_le hm⟩,hh p h⟩
  obtain ⟨μ,φ,hφ,hμ⟩ := extract_empirical (isCompact_Icc.prod square_compact) hcompact
  have hφ' := hφ.tendsto_atTop
  have he := coordinate_product hn hc hr htyp ht hs ha hb hpos hφ' hμ
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ continuous_snd
  obtain ⟨m,hm⟩ := hp L Δ
  have hB := hm.mono (Nat.le_succ _)
  have hout := hφ'.eventually (fitted_facts hB (Nat.succ_pos _) had hw hn hc hr ha hb hsize)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hout
  let ψ := fun n => φ (n + N)
  have hψ := hφ'.comp (tendsto_add_atTop_nat N)
  have hgood (n : ℕ) : (B (ψ n)).card = (Q (ψ n)).card ∧ (∀ p ∈ B (ψ n), p ∈ square) ∧
      InjOn Prod.fst (B (ψ n) : Set Pt) ∧
      (empirical (Q (ψ n)) (g (ψ n))).map Prod.snd = empirical (B (ψ n)) id ∧
      ∃ (D' : SimpleGraph Pt) (w' : Pt → Pt), Admissible L t Δ (B (ψ n)) D' ∧
        IsMotion (B (ψ n)) w' ∧ ¬ IsProjectiveOn (B (ψ n)) w' :=
    hN _ (Nat.le_add_left N n)
  choose D' w' hf' using fun n => (hgood n).2.2.2.2
  obtain ⟨hprob,hdiff,hmem⟩ := xi_properties hc hpos hd
  refine ⟨B ∘ ψ,D',w',xi P x z y a b,μ.map Prod.snd,fun n => (hf' n).1,fun n => (hf' n).2,
    ?_,fun n => (hgood n).2.1,fun n => (hgood n).2.2.1,hprob,hdiff,hmem,he,?_⟩
  · exact (hsize.comp hψ).congr' (Eventually.of_forall fun n => (hgood n).1.symm)
  · exact (hlim.comp (tendsto_add_atTop_nat N)).congr'
      (Eventually.of_forall fun n => (hgood n).2.2.2.1)

end
end BLBC.Sweep
