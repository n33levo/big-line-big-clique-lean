import Manuscript.Strips
import Submission.Route
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! §3.3. Generic rotating projections, path independence via all minors,
and the exact cardinality of the finite projective plane. -/
namespace BLBC.Manuscript
open Matrix Classical Finset
noncomputable section
set_option maxHeartbeats 1000000

def Rotates (P : Finset Pt) (s θ : ℝ) : Prop :=
  Set.InjOn (projection θ) (P : Set Pt) ∧ ∀ p ∈ P, ∀ q ∈ P,
    toLex (sh s p) < toLex (sh s q) ↔ projection θ p < projection θ q

/-- The convention for a tie gives exactly the order on the next open arc. -/
theorem interval_of_angles (P : Finset Pt) (s : ℝ) :
    ∃ t > s, ∀ u ∈ Set.Ioo s t, Rotates P s (Real.arctan u) := by
  let E := (events P).filter (s < ·)
  obtain ⟨t,ht,hm⟩ : ∃ t > s, ∀ e ∈ E, t ≤ e := by
    by_cases h : E.Nonempty
    · exact ⟨E.min' h, (mem_filter.mp (min'_mem _ h)).2, fun _ he => min'_le _ _ he⟩
    exact ⟨s+1,by linarith,fun e he => (h ⟨e,he⟩).elim⟩
  refine ⟨t,ht,?_⟩
  intro u hu
  have hg : Set.InjOn (fun p => (sh u p).1) (P : Set Pt) := by
    intro p hp q hq he
    change p.1 + u*p.2 = q.1 + u*q.2 at he
    by_cases h : p.2 = q.2
    · exact Prod.ext (by rw [h] at he; linarith) h
    have hev : ev p q = u := (div_eq_iff (sub_ne_zero.mpr (Ne.symm h))).mpr (by linarith)
    exact (hu.2.not_ge (hm _ (mem_filter.mpr ⟨hev ▸ ev_mem_events hp hq h,hu.1⟩))).elim
  constructor
  · intro p hp q hq he
    apply hg hp hq
    exact le_antisymm (le_of_not_gt (fun h => (rotate u q p |>.mpr h).ne he.symm))
      (le_of_not_gt (fun h => (rotate u p q |>.mpr h).ne he))
  intro p hp q hq
  have h : toLex (sh s p) < toLex (sh s q) ↔ toLex (sh u p) < toLex (sh u q) := by
    by_contra hn
    obtain ⟨h,h₁,h₂⟩ := flip_ev hu.1.le hn
    exact (h₂.trans_lt hu.2).not_ge (hm _ (mem_filter.mpr ⟨ev_mem_events hp hq h,h₁⟩))
  rw [h, rotate, Prod.Lex.toLex_lt_toLex]
  refine or_iff_left (fun he => ?_)
  have h' := hg hp hq he.1
  exact he.2.ne (congrArg (fun p => (sh u p).2) h')

/-- Conversely every generic angle of the open half-turn occurs. -/
theorem angle_order (P : Finset Pt) (θ : ℝ) (h : -(Real.pi/2) < θ) (h' : θ < Real.pi/2)
    (hg : Set.InjOn (projection θ) (P : Set Pt)) : Rotates P (Real.tan θ) θ := by
  refine ⟨hg,?_⟩
  intro p hp q hq
  have he := rotate (Real.tan θ) p q
  rw [Real.arctan_tan h h'] at he
  rw [he, Prod.Lex.toLex_lt_toLex]
  refine or_iff_left (fun hh => ?_)
  have he' := rotate (Real.tan θ) q p
  rw [Real.arctan_tan h h'] at he'
  have e := hg hp hq (le_antisymm (le_of_not_gt (fun a => (he'.mp a).ne hh.1.symm))
      (le_of_not_gt (fun a => (he.mp a).ne hh.1)))
  exact hh.2.ne (congrArg (fun p => (sh (Real.tan θ) p).2) e)

/-- The interval really is a strip of a generic orthogonal projection. -/
theorem strip {P : Finset Pt} {s : ℝ} {m j : ℕ} (h : j + m ≤ P.card) (hm : 1 ≤ m) :
    ConvexRestriction P (win P s m j) := by
  obtain ⟨t,ht,ht'⟩ := interval_of_angles P s
  obtain ⟨u,hu⟩ := exists_between ht
  let θ := Real.arctan u
  obtain ⟨hg,he⟩ := ht' u hu
  obtain ⟨lo, hlo, hlo'⟩ := exists_rank (P := P) (s := s) (a := j) (by omega)
  obtain ⟨hi, hhi, hhi'⟩ := exists_rank (P := P) (s := s) (a := j + m - 1) (by omega)
  let C := {x | projection θ lo ≤ projection θ x ∧ projection θ x ≤ projection θ hi}
  have le (p q : Pt) (hp : p ∈ P) (hq : q ∈ P) :
      projection θ p ≤ projection θ q ↔ rank P s p ≤ rank P s q := by
    rw [rank_le_iff hp hq, ← not_lt, ← not_lt, he q hq p hp]
  refine ⟨filter_subset _ _, C,?_,?_⟩
  · rintro p ⟨hl,hp⟩ q ⟨hl',hq⟩ a b ha hb hab
    have e : projection θ (a • p + b • q) = a * projection θ p + b * projection θ q := by
      simp [projection]; ring
    change projection θ lo ≤ _ ∧ _ ≤ projection θ hi
    rw [e]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hl ha, mul_le_mul_of_nonneg_left hl' hb,
        congrArg (· * projection θ lo) hab]
    · linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb,
        congrArg (· * projection θ hi) hab]
  · intro p hp
    simp only [C, Set.mem_ofPred_eq, win, mem_filter, hp, true_and, le lo p hlo hp,
      le p hi hp hhi, hlo', hhi']
    omega

variable {k : ℕ} {F : Type} [Field F] (φ : RR k →+* F)

theorem path_minors {c₀ c₁ c₂ : LabCfg k} (h₁ : Rigid c₁.img) (h₂ : Rigid c₂.img) {l₁ l₂ : Lab k}
    (hp : c₁.pt l₁ = c₂.pt l₂) {A₁ A₂ : Matrix (Fin 3) (Fin 3) (RR k)}
    {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0)
    (e₁ : c₀.M * c₁.M⁻¹ = lam₁ • A₁.map (ιR k)) (e₂ : c₀.M * c₂.M⁻¹ = lam₂ • A₂.map (ιR k)) :

    ∀ i j, redv φ c₁ h₁ l₁ A₁ i * redv φ c₂ h₂ l₂ A₂ j =
      redv φ c₁ h₁ l₁ A₁ j * redv φ c₂ h₂ l₂ A₂ i := by
  obtain ⟨r₁, hr₁0, hr₁⟩ := c₁.N_eq_smul l₁
  obtain ⟨r₂, hr₂0, hr₂⟩ := c₂.N_eq_smul l₂
  have k1 := ιv_transported h₁ l₁ hlam₁ e₁ hr₁
  have k2 := ιv_transported h₂ l₂ hlam₂ e₂ hr₂
  rw [← hp] at k2

  intro i j
  unfold redv
  rw [← map_mul, ← map_mul]
  apply congrArg φ
  apply ιR_injective k
  rw [map_mul, map_mul]
  have a := congrFun k1 i
  have b := congrFun k1 j
  have c := congrFun k2 i
  have d := congrFun k2 j
  simp only [ιv, Pi.smul_apply, smul_eq_mul] at a b c d
  rw [a,b,c,d]
  ring

lemma same_point (a b : Fin 3 → F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ i j, a i * b j = a j * b i) :
    Projectivization.mk F a ha = Projectivization.mk F b hb := by
  obtain ⟨i,hi⟩ : ∃ i, b i ≠ 0 := Function.ne_iff.mp hb
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨a i / b i, ?_⟩
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
  exact ((eq_div_iff hi).mpr (h j i)).symm

lemma plane_count (K : Type) [Field K] [Finite K] :
    Nat.card (Projectivization K (Fin 3 → K)) = Nat.card K ^ 2 + Nat.card K + 1 := by
  rw [Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp)]
  simp [Finset.sum_range_succ]
  ring

theorem bounded_of_rigid_windows (L k : ℕ) (hk : 4 * L < k + 4) :
    ∃ B : ℕ, ∀ P : Finset Pt, LineBound P L →
      (∀ W, ConvexRestriction P W → W.card = k + 4 → Rigid W) → P.card ≤ B := by
  -- Gens contains the inverses of the required nonzero minors and determinants.
  obtain ⟨F, _, _, φ, _⟩ := Submission.lemma_3_2 (Gens k) (submitted_Gens_finite k)
    ∅ Set.finite_empty (by simp)
  refine ⟨max (k + 4) (Nat.card F ^ 2 + Nat.card F + 1), fun P hL hrig => ?_⟩
  by_contra hbig
  rw [not_le, max_lt_iff] at hbig
  obtain ⟨hmn, hbig⟩ := hbig
  have h3 : 3 * L < k + 4 := by omega
  have hwin : ∀ s j, j + (k + 4) ≤ P.card → ∀ c : LabCfg k, c.img = win P s (k + 4) j →
      Rigid c.img := by
    intro s j hj c hc
    rw [hc]
    exact hrig _ (strip hj (by omega)) (card_win hj)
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
    exact same_point _ _ _ _ (path_minors φ h₁ h₂ (hl₁.trans hl₂.symm) hlam₁ hlam₂ e₁ e₂)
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
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, plane_count] at hcard
  omega


end
end BLBC.Manuscript
