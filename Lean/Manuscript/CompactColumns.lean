import Manuscript.LeftLimits
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! The comparison bounds and simultaneous extraction on page 14. -/
namespace BLBC.Manuscript.Columns
open Filter Topology
set_option maxHeartbeats 800000

theorem bounds (P R : ℕ → ℚ → ℚ → ℝ)
    (h00 : ∀ᶠ j in atTop, P j 0 0 = 0 ∧ R j 0 0 = 0)
    (h11 : ∀ᶠ j in atTop, P j 1 1 + R j 1 1 = 1)
    (hP : ∀ u v u' v' : ℚ, u < u' → ∀ᶠ j in atTop, P j u v < P j u' v')
    (hR : ∀ u v u' v' : ℚ, v < v' → ∀ᶠ j in atTop, R j u v < R j u' v')
    (hS : ∀ u v u' v' : ℚ, u + v < u' + v' →
      ∀ᶠ j in atTop, P j u v + R j u v < P j u' v' + R j u' v')
    (u v : ℚ) : ∃ a b, ∀ j, P j u v ∈ Set.Icc a b := by
  have inner (a b : ℚ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
      ∀ᶠ j in atTop, 0 < P j a b ∧ P j a b < 1 ∧ 0 < R j a b ∧ R j a b < 1 := by
    filter_upwards [h00,h11,hP 0 0 a b ha,hR 0 0 a b hb,hS a b 1 1 (by linarith)]
      with j hj hk h₁ h₂ h₃
    obtain ⟨hp,hr⟩ := hj
    constructor
    · linarith
    exact ⟨by linarith, by linarith, by linarith⟩
  have mid (a b : ℚ) (hb : 0 < b) (hb' : b < 1) :
      ∀ᶠ j in atTop, 0 < R j a b ∧ R j a b < 1 := by
    filter_upwards [inner (1/2) (b/2) (by norm_num) (by norm_num) (by linarith) (by linarith),
      inner (1/2) ((1+b)/2) (by norm_num) (by norm_num) (by linarith) (by linarith),
      hR (1/2) (b/2) a b (by linarith), hR a b (1/2) ((1+b)/2) (by linarith)]
      with j hl hr h₁ h₂
    exact ⟨hl.2.2.1.trans h₁,h₂.trans hr.2.2.2⟩
  have step (a : ℚ) : ∀ᶠ j in atTop, P j (a+3/8) (1/4) < P j a (3/4) + 1 := by
    filter_upwards [mid (a+3/8) (1/4) (by norm_num) (by norm_num),
      mid a (3/4) (by norm_num) (by norm_num),
      hS (a+3/8) (1/4) a (3/4) (by linarith)] with j h₁ h₂ h₃
    linarith [h₁.1,h₂.2]
  have moves (n : ℕ) : ∀ᶠ j in atTop,
      -(n:ℝ) < P j (1/2 - (n:ℚ)/4) (1/4) ∧
      P j (1/2 + (n:ℚ)/4) (3/4) < n + 1 := by
    induction n with
    | zero =>
      filter_upwards [inner (1/2) (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        inner (1/2) (3/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)] with j hl hr
      simpa using And.intro hl.1 hr.2.1
    | succ n ih =>
      let a : ℚ := 1/2 - n/4 - 3/8
      let b : ℚ := 1/2 + n/4
      have el : a + 3/8 = 1/2 - n/4 := by unfold a; ring
      filter_upwards [ih,step a,step b,
        hP a (3/4) (1/2 - ((n+1:ℕ):ℚ)/4) (1/4) (by unfold a; push_cast; linarith),
        hP (1/2 + ((n+1:ℕ):ℚ)/4) (3/4) (b+3/8) (1/4) (by unfold b; push_cast; linarith)]
        with j hj hl hr h₁ h₂
      rw [el] at hl
      obtain ⟨hj,hj'⟩ := hj
      change P j b (3/4) < n + 1 at hj'
      rw [Nat.cast_succ (R := ℝ)]
      constructor <;> linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (4 * |u-1/2|)
  have lo : 1/2 - (n:ℚ)/4 < u := by linarith [neg_le_abs (u-1/2)]
  have hi : u < 1/2 + (n:ℚ)/4 := by linarith [le_abs_self (u-1/2)]
  have hev : ∀ᶠ j in atTop, -(n:ℝ) ≤ P j u v ∧ P j u v ≤ n+1 := by
    filter_upwards [moves n, hP _ (1/4) u v lo, hP u v _ (3/4) hi] with j hj h₁ h₂
    exact ⟨(hj.1.trans h₁).le,(h₂.trans hj.2).le⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  have hf := (Finset.range N).finite_toSet.image (fun j => P j u v)
  obtain ⟨l,hl⟩ := hf.bddBelow
  obtain ⟨r,hr⟩ := hf.bddAbove
  refine ⟨min l (-n:ℝ), max r (n+1:ℝ),fun j => ?_⟩
  rcases lt_or_ge j N with hj | hj
  · have hj' : P j u v ∈ (fun j => P j u v) '' (↑(Finset.range N) : Set ℕ) :=
      ⟨j,Finset.mem_range.mpr hj,rfl⟩
    exact ⟨min_le_of_left_le (hl hj'),le_max_of_le_left (hr hj')⟩
  exact ⟨min_le_of_right_le (hN _ hj).1,le_max_of_le_right (hN _ hj).2⟩

theorem three_columns (P R : ℕ → ℚ → ℚ → ℝ)
    (h00 : ∀ᶠ j in atTop, P j 0 0 = 0 ∧ R j 0 0 = 0)
    (h11 : ∀ᶠ j in atTop, P j 1 1 + R j 1 1 = 1)
    (hP : ∀ u v u' v' : ℚ, u < u' → ∀ᶠ j in atTop, P j u v < P j u' v')
    (hR : ∀ u v u' v' : ℚ, v < v' → ∀ᶠ j in atTop, R j u v < R j u' v')
    (hS : ∀ u v u' v' : ℚ, u + v < u' + v' →
      ∀ᶠ j in atTop, P j u v + R j u v < P j u' v' + R j u' v')
    (u v : ℚ) :
    Tendsto (fun j => P j u v) atTop (𝓝 ((u : ℝ) / 2)) ∧
      Tendsto (fun j => R j u v) atTop (𝓝 ((v : ℝ) / 2)) := by
  choose a b h using fun p : Q => bounds P R h00 h11 hP hR hS p.1 p.2
  choose c d k using fun p : Q =>
    bounds (fun j r s => R j s r) (fun j r s => P j s r)
      (h00.mono fun _ hj => ⟨hj.2,hj.1⟩) (h11.mono fun _ hj => by linarith)
      (fun r s r' s' h' => hR s r s' r' h') (fun r s r' s' h' => hP s r s' r' h')
      (fun r s r' s' h' => (hS s r s' r' (by linarith)).mono fun _ hj => by linarith) p.2 p.1
  let X : ℕ → Q → ℝ × ℝ := fun j p => (P j p.1 p.2,R j p.1 p.2)
  let K := fun p => Set.Icc (a p) (b p) ×ˢ Set.Icc (c p) (d p)
  have hc := isCompact_pi_infinite (s := K) (fun _ => isCompact_Icc.prod isCompact_Icc)
  suffices H : Tendsto (fun j => X j (u,v)) atTop (𝓝 ((u:ℝ)/2,(v:ℝ)/2)) by
    rw [nhds_prod_eq] at H
    exact ⟨H.fst,H.snd⟩
  apply tendsto_of_subseq_tendsto
  intro ns hn
  obtain ⟨Y,-,ms,hm,ht⟩ := hc.tendsto_subseq (x := X ∘ ns) (fun i p => ⟨h p _,k p _⟩)
  let f : Q → ℝ := fun p => (Y p).1
  let g : Q → ℝ := fun p => (Y p).2
  let σ := ns ∘ ms
  have hσ : Tendsto σ atTop atTop := hn.comp hm.tendsto_atTop
  have hf (p : Q) : Tendsto (fun j => P (σ j) p.1 p.2) atTop (𝓝 (f p)) :=
    by
      have e := tendsto_pi_nhds.mp ht p
      rw [nhds_prod_eq] at e
      exact e.fst
  have hg (p : Q) : Tendsto (fun j => R (σ j) p.1 p.2) atTop (𝓝 (g p)) :=
    by
      have e := tendsto_pi_nhds.mp ht p
      rw [nhds_prod_eq] at e
      exact e.snd
  have of' : Ordered f first := by
    constructor
    · intro p q hp
      have hp' : p.1 < q.1 := by simpa [first] using hp
      exact le_of_tendsto_of_tendsto (hf p) (hf q)
        (hσ.eventually ((hP _ _ _ _ hp').mono fun _ hj => hj.le))
    · intro x y hxy
      obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn hxy
      exact ⟨(r,0),h₁,h₂⟩
  have og : Ordered g second := by
    constructor
    · intro p q hp
      have hp' : p.2 < q.2 := by simpa [second] using hp
      exact le_of_tendsto_of_tendsto (hg p) (hg q)
        (hσ.eventually ((hR _ _ _ _ hp').mono fun _ hj => hj.le))
    · intro x y hxy
      obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn hxy
      exact ⟨(0,r),h₁,h₂⟩
  have os : Ordered (f+g) total := by
    constructor
    · intro p q hp
      have hp' : p.1+p.2 < q.1+q.2 := by unfold total first second at hp; exact_mod_cast hp
      exact le_of_tendsto_of_tendsto ((hf p).add (hg p)) ((hf q).add (hg q))
        (hσ.eventually ((hS _ _ _ _ hp').mono fun _ hj => hj.le))
    · intro x y hxy
      obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn hxy
      exact ⟨(r,0),by simpa [total,first,second] using And.intro h₁ h₂⟩
  have hz : f (0,0) = 0 ∧ g (0,0) = 0 :=
    ⟨tendsto_nhds_unique (hf (0,0)) (tendsto_const_nhds.congr'
      ((hσ.eventually h00).mono fun _ hj => hj.1.symm)),
     tendsto_nhds_unique (hg (0,0)) (tendsto_const_nhds.congr'
      ((hσ.eventually h00).mono fun _ hj => hj.2.symm))⟩
  have ho : f (1,1) + g (1,1) = 1 :=
    tendsto_nhds_unique ((hf (1,1)).add (hg (1,1)))
      (tendsto_const_nhds.congr' ((hσ.eventually h11).mono fun _ hj => hj.symm))
  obtain ⟨h₁,h₂⟩ := uniqueness f g of' og os hz ho (u,v)
  have he : Y (u,v) = ((u:ℝ)/2,(v:ℝ)/2) := Prod.ext h₁ h₂
  refine ⟨ms,?_⟩
  rw [← he]
  exact tendsto_pi_nhds.mp ht (u,v)

end BLBC.Manuscript.Columns
