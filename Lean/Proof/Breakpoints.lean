import BLBC.Section6.Probes
import BLBC.Section5.Lemma51
import Proof.Tests

/-! Section 6.1. The finite lists of rational slope changes and the
paper's finite lists of rational breakpoints with rational function
values represent exactly the same functions on [0,1]. -/
namespace BLBC.Sweep.RationalPL
open Classical Filter Topology Set Metric Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 3200


/-- Rational values at all knots and linear interpolation on each
successive interval, including the two endpoints of the unit interval. -/
def PaperTest (f : ℝ → ℝ) : Prop :=
  ∃ S : Finset ℚ, 0 ∈ S ∧ 1 ∈ S ∧ (∀ q ∈ S, 0 ≤ q ∧ q ≤ 1) ∧
    (∀ q ∈ S, ∃ v : ℚ, f q = v) ∧
    ∀ a ∈ S, ∀ b ∈ S, a < b → (∀ c ∈ S, a < c → c < b → False) →
      ∀ x ∈ Set.Icc (a:ℝ) b, f x = f a + (f b - f a) / ((b:ℝ) - a) * (x-a)

lemma add_knot (s : Code) (a d : ℚ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    test (s.1,(a,d)::s.2) x = test s x + (d:ℝ) * max (x-a) 0 := by
  change (s.1:ℝ) + ((d:ℝ) * hinge a x + pieces s.2 x) =
    (s.1:ℝ) + pieces s.2 x + _
  rw [hinge_eval hx]
  ring

theorem encode {f : ℝ → ℝ} (hf : PaperTest f) :
    ∃ s : Code, EqOn f (test s) (Set.Icc 0 1) := by
  obtain ⟨S,h0,h1,hS,hval,hlin⟩ := hf
  let earlier := fun b : ℚ => S.filter (fun q => q < b)
  have go (n : ℕ) (b : ℚ) (hb : b ∈ S) (hn : (earlier b).card ≤ n) :
      ∃ (s : Code) (d : ℚ), EqOn f (test s) (Set.Icc 0 b) ∧
        ∀ x ∈ Set.Icc (b:ℝ) 1, test s x = f b + d * (x-b) := by
    induction n using Nat.strong_induction_on generalizing b with
    | ind n ih =>
      by_cases he : b = 0
      · subst b
        obtain ⟨v,hv⟩ := hval 0 h0
        refine ⟨(v,[]),0,?_,?_⟩
        · intro x hx
          simp only [Rat.cast_zero,Set.mem_Icc] at hx
          rw [le_antisymm hx.2 hx.1]
          simpa [test,pieces] using hv
        intro x _
        simpa [test,pieces] using hv.symm
      have hb' := lt_of_le_of_ne (hS _ hb).1 (Ne.symm he)
      have hne : (earlier b).Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h0,hb'⟩⟩
      let a := (earlier b).max' hne
      have he := Finset.mem_filter.mp (show a ∈ earlier b from Finset.max'_mem _ hne)
      have ha := he.1
      have hab := he.2
      have hlt : (earlier a).card < (earlier b).card := by
        apply Finset.card_lt_card
        constructor
        · intro x hx
          obtain ⟨hx,hxa⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hx,hxa.trans hab⟩
        intro hs
        exact (lt_irrefl a) (Finset.mem_filter.mp
          (hs (show a ∈ earlier b from Finset.max'_mem _ hne))).2
      obtain ⟨s,d,hf',ht⟩ := ih _ (hlt.trans_le hn) a ha le_rfl
      obtain ⟨u,hu⟩ := hval a ha
      obtain ⟨v,hv⟩ := hval b hb
      let r := (v-u)/(b-a)
      have hr : (r:ℝ) = (f b - f a) / ((b:ℝ)-a) := by simp [r,hu,hv]
      have ha0 : (0:ℝ) ≤ a := by exact_mod_cast (hS a ha).1
      have hb1 : (b:ℝ) ≤ 1 := by exact_mod_cast (hS b hb).2
      have hab' : (a:ℝ) < b := by exact_mod_cast hab
      have hl := hlin a ha b hb hab (fun c hc hac hcb =>
        hac.not_ge (Finset.le_max' _ _ (show c ∈ earlier b from Finset.mem_filter.mpr ⟨hc,hcb⟩)))
      refine ⟨(s.1,(a,r-d)::s.2),r,?_,?_⟩
      · intro x hx
        have hx1 := hx.2.trans hb1
        rw [add_knot _ _ _ ⟨hx.1,hx1⟩]
        rcases le_total x (a:ℝ) with h|h
        · rw [max_eq_right (sub_nonpos.mpr h),mul_zero,add_zero]
          exact hf' ⟨hx.1,h⟩
        rw [ht x ⟨h,hx1⟩,hl x ⟨h,hx.2⟩,← hr,max_eq_left (sub_nonneg.mpr h),Rat.cast_sub]
        ring
      intro x hx
      have hax := hab'.le.trans hx.1
      have hev : f b = f a + (r:ℝ) * ((b:ℝ)-a) := by
        rw [hr,div_mul_cancel₀ _ (sub_ne_zero.mpr hab'.ne')]
        ring
      rw [add_knot _ _ _ ⟨ha0.trans hax,hx.2⟩,ht x ⟨hax,hx.2⟩,
        max_eq_left (sub_nonneg.mpr hax),Rat.cast_sub,hev]
      ring
  obtain ⟨s,_,hs,_⟩ := go _ 1 h1 le_rfl
  exact ⟨s,by simpa using hs⟩

theorem included {f : ℝ → ℝ} (hf : PaperTest f) :
    ∃ i : Augment Probe, EqOn f (augment probe i) (Set.Icc 0 1) := by
  obtain ⟨s,hs⟩ := encode hf
  exact ⟨.inr (.inr (.inr s)),hs⟩

abbrev Line := ℚ × ℚ
def val (l : Line) (x : ℝ) : ℝ := l.1 + l.2 * x
def cross (p : Line × Line) := (p.2.1 - p.1.1) / (p.1.2 - p.2.2)

def FiniteLines (f : ℝ → ℝ) := ∃ L : Finset Line,
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∃ l ∈ L, f x = val l x

lemma at_cross {l m : Line} (hne : m ≠ l) {x : ℝ} (he : val l x = val m x) :
    x = (cross (l,m) : ℝ) := by
  unfold val at he
  have hd : l.2 ≠ m.2 := by
    intro h
    rw [h] at he
    exact hne (Prod.ext (by exact_mod_cast (add_right_cancel he).symm) h.symm)
  simp only [cross,Rat.cast_div,Rat.cast_sub]
  apply (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast hd))).mpr
  linarith

lemma paper_of_finite {f : ℝ → ℝ} (hf : Continuous f) (h : FiniteLines f) : PaperTest f := by
  obtain ⟨L,hL⟩ := h
  let S := insert 0 (insert 1 (((L ×ˢ L).image cross).filter (fun q => 0 ≤ q ∧ q ≤ 1)))
  have hs (u : ℚ) (hu : u ∈ S) : 0 ≤ u ∧ u ≤ 1 := by
    simp only [S,Finset.mem_insert,Finset.mem_filter] at hu
    rcases hu with rfl|rfl|⟨_,h⟩
    · simp
    · simp
    exact h
  refine ⟨S,by simp [S],by simp [S],hs,?_,?_⟩
  · intro q hq
    obtain ⟨l,_,he⟩ := hL q ⟨by exact_mod_cast (hs q hq).1,by exact_mod_cast (hs q hq).2⟩
    exact ⟨l.1+l.2*q,by simpa [val] using he⟩
  intro a ha b hb hab hgap
  have h₀ : (0:ℝ) ≤ a := by exact_mod_cast (hs a ha).1
  have h₁ : (b:ℝ) ≤ 1 := by exact_mod_cast (hs b hb).2
  have hab' : (a:ℝ) < b := by exact_mod_cast hab
  let I := Set.Ioo (a:ℝ) (b:ℝ)
  have hI : I ⊆ Set.Icc (0:ℝ) 1 :=
    fun _ hx => ⟨h₀.trans hx.1.le,hx.2.le.trans h₁⟩
  obtain ⟨x,hx⟩ := Set.nonempty_Ioo.mpr hab'
  obtain ⟨l,hl,hel⟩ := hL x (hI hx)
  let A := fun m => {y : ℝ | f y = val m y}
  have hc (m : Line) : Continuous (val m) := by unfold val; fun_prop
  have hcl (m) : IsClosed (A m) := isClosed_eq hf (hc m)
  let B := ⋃ m ∈ L.erase l, A m
  have hB : IsClosed B := isClosed_biUnion_finset fun _ _ => hcl _
  have hcover : I ⊆ A l ∪ B := by
    intro y hy
    obtain ⟨m,hm,e⟩ := hL _ (hI hy)
    by_cases he : m = l
    · exact .inl (he ▸ e)
    exact .inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨he,hm⟩) e)
  have he : EqOn f (val l) I := by
    intro y hy
    by_contra hnot
    have hy' : y ∈ B := (hcover hy).resolve_left hnot
    obtain ⟨z,hz,hel',hB'⟩ := isPreconnected_closed_iff.mp
      (show IsPreconnected I from isPreconnected_Ioo) _ _ (hcl l) hB hcover
      ⟨x,hx,hel⟩ ⟨y,hy,hy'⟩
    obtain ⟨m,hm,hem⟩ := Set.mem_iUnion₂.mp hB'
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hm
    have hz' := at_cross hne ((show f z = val l z from hel').symm.trans hem)
    have ha' : a < cross (l,m) := by
      have e := hz.1
      rw [hz'] at e
      exact_mod_cast e
    have hb' : cross (l,m) < b := by
      have e := hz.2
      rw [hz'] at e
      exact_mod_cast e
    have hmem : cross (l,m) ∈ S := by
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(l,m),mem_product.mpr ⟨hl,hm⟩,rfl⟩,?_,?_⟩))
      · exact (hs a ha).1.trans ha'.le
      · exact hb'.le.trans (hs b hb).2
    exact hgap _ hmem ha' hb'
  have he' : EqOn f (val l) (Set.Icc (a:ℝ) b) := by
    rw [← closure_Ioo hab'.ne]
    exact he.closure hf (hc l)
  intro y hy
  rw [he' hy,he' (Set.left_mem_Icc.mpr hab'.le),he' (Set.right_mem_Icc.mpr hab'.le)]
  unfold val
  have e : (b:ℝ) - a ≠ 0 := sub_ne_zero.mpr hab'.ne'
  field_simp
  ring

lemma pieces_lines (l : List (ℚ × ℚ)) : FiniteLines (pieces l) := by
  induction l with
  | nil =>
    refine ⟨{(0,0)},fun x _ => ⟨(0,0),by simp,?_⟩⟩
    simp [pieces,val]
  | cons p l ih =>
    obtain ⟨a,d⟩ := p
    obtain ⟨L,hL⟩ := ih
    let merge := fun p : Line => (p.1-d*a,p.2+d)
    refine ⟨L ∪ L.image merge,fun x hx => ?_⟩
    obtain ⟨m,hm,he⟩ := hL x hx
    change ∃ q ∈ _, (d:ℝ)* hinge a x + pieces l x = val q x
    rw [hinge_eval hx,he]
    rcases le_total x (a:ℝ) with h|h
    · exact ⟨m,mem_union_left _ hm,by rw [max_eq_right (sub_nonpos.mpr h),mul_zero,zero_add]⟩
    refine ⟨merge m,mem_union_right _ (Finset.mem_image_of_mem _ hm),?_⟩
    simp only [merge,max_eq_left (sub_nonneg.mpr h),val,Rat.cast_sub,Rat.cast_mul,Rat.cast_add]
    ring

lemma test_lines (s : Code) : FiniteLines (test s) := by
  obtain ⟨L,hL⟩ := pieces_lines s.2
  let shift := fun p : Line => (p.1+s.1,p.2)
  refine ⟨L.image shift,fun x hx => ?_⟩
  obtain ⟨m,hm,he⟩ := hL x hx
  refine ⟨shift m,Finset.mem_image_of_mem _ hm,?_⟩
  change (s.1:ℝ) + pieces s.2 x = _
  rw [he]
  simp only [shift,val,Rat.cast_add]
  ring

theorem test_breakpoints (s : Code) : PaperTest (test s) :=
  paper_of_finite (test s).continuous (test_lines s)

lemma clip_lines {f : ℝ → ℝ} (h : FiniteLines f) : FiniteLines (fun x => clip (f x)) := by
  obtain ⟨L,hL⟩ := h
  refine ⟨insert (1,0) (insert (0,0) L),fun x hx => ?_⟩
  rcases le_total (f x) 0 with h|h
  · refine ⟨(0,0),by simp,?_⟩
    change min (max (f x) 0) 1 = _
    simp [max_eq_right h,val]
  rcases le_total 1 (f x) with h'|h'
  · refine ⟨(1,0),by simp,?_⟩
    change min (max (f x) 0) 1 = _
    simp [max_eq_left h,min_eq_right h',val]
  obtain ⟨m,hm,e⟩ := hL x hx
  exact ⟨m,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(clip_eq ⟨h,h'⟩).trans e⟩

lemma ramp_lines (q : ℚ) (n : ℕ) : FiniteLines (ramp q n) := by
  apply clip_lines (f := fun x => 1 - (n:ℝ)*(x-q))
  let m : Line := (1+n*q,-n)
  refine ⟨{m},fun x _ => ⟨m,by simp,?_⟩⟩
  simp only [val,m,Rat.cast_add,Rat.cast_mul,Rat.cast_one,Rat.cast_neg,Rat.cast_natCast]
  ring

lemma probe_lines (p : Probe) : FiniteLines (probe p) := by
  apply clip_lines (f := fun x => 2 - (p.2+1:ℝ)*infDist x (centers p.1))
  let K : ℚ := p.2+1
  let a := fun q : ℚ => (2+K*q,-K)
  let b := fun q : ℚ => (2-K*q,K)
  refine ⟨insert (2,0) (p.1.image a ∪ p.1.image b),fun x _ => ?_⟩
  by_cases he : centers p.1 = ∅
  · exact ⟨(2,0),by simp,by simp [he,val]⟩
  have hc : IsCompact (centers p.1) := ((p.1.finite_toSet).image _).isCompact
  obtain ⟨y,⟨q,hq,rfl⟩,hd⟩ := hc.exists_infDist_eq_dist (Set.nonempty_iff_ne_empty.mpr he) x
  simp only [hd,Real.dist_eq]
  rcases le_total (q:ℝ) x with hx|hx
  · refine ⟨a q,Finset.mem_insert_of_mem (mem_union_left _ (Finset.mem_image_of_mem _ hq)),?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    simp [a,K,val]
    ring
  refine ⟨b q,Finset.mem_insert_of_mem (mem_union_right _ (Finset.mem_image_of_mem _ hq)),?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hx)]
  simp [b,K,val]
  ring

theorem all_tests (i : Augment Probe) : PaperTest (augment probe i) := by
  apply paper_of_finite (augment probe i).continuous
  rcases i with p|b|p|s
  · exact probe_lines p
  · cases b
    · refine ⟨{(1,0)},fun x _ => ⟨(1,0),by simp,?_⟩⟩
      simp [augment,coord,val]
    refine ⟨{(0,1)},fun x hx => ⟨(0,1),by simp,?_⟩⟩
    simp [augment,coord,val,clip_eq hx]
  · exact ramp_lines _ _
  exact test_lines s

theorem family_exact (f : ℝ → ℝ) :
    PaperTest f ↔ ∃ i : Augment Probe, EqOn f (augment probe i) (Set.Icc 0 1) := by
  refine ⟨included,?_⟩
  rintro ⟨i,hi⟩
  obtain ⟨S,h0,h1,hS,hv,hl⟩ := all_tests i
  have he (q : ℚ) (hq : q ∈ S) : f q = augment probe i q :=
    hi ⟨by exact_mod_cast (hS q hq).1,by exact_mod_cast (hS q hq).2⟩
  refine ⟨S,h0,h1,hS,fun q hq => by rw [he q hq]; exact hv q hq,?_⟩
  intro a ha b hb hab hc x hx
  have hx' : x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_trans (by exact_mod_cast (hS _ ha).1) hx.1,hx.2.trans (by exact_mod_cast (hS _ hb).2)⟩
  rw [hi hx',he a ha,he b hb]
  exact hl _ ha _ hb hab hc _ hx

#print axioms family_exact

end
end BLBC.Sweep.RationalPL
