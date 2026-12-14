import BLBC.Section4.Tiling

/-!
# The finite marks and the multiplicities of the adjacent projections
-/
namespace BLBC.Sweep
open Classical Finset
noncomputable section

abbrev PairMark := Pt × ℝ × ℝ
abbrev TripleMark := Pt × ℝ × ℝ × ℝ

def pairMark (P : Finset Pt) (p : Pt × Pt) : PairMark :=
  (base P p.1 p.2, R P p.1, R P p.2)
def hidden (P : Finset Pt) := (pairs P).filter fun p => ¬ Visible P p.1 p.2

def middle (P : Finset Pt) (p : Pt × Pt) :=
  if h : ∃ k ∈ P, k ∈ openSegment ℝ p.1 p.2 then h.choose else p.1

def tripleMark (P : Finset Pt) (p : Pt × Pt) : TripleMark :=
  (base P p.1 p.2, R P p.1, R P (middle P p), R P p.2)

def ends (x : TripleMark) : PairMark := (x.1,x.2.1,x.2.2.2)

def adj (left : Bool) (x : TripleMark) : PairMark :=
  if left then (x.1,x.2.1,x.2.2.1) else (x.1,x.2.2.1,x.2.2.2)

def side (P : Finset Pt) (left : Bool) (p : Pt × Pt) :=
  if left then (p.1,middle P p) else (middle P p,p.2)

variable {P : Finset Pt} {p : Pt × Pt} {i j : Pt}

lemma middle_spec (h : p ∈ hidden P) :
    middle P p ∈ P ∧ middle P p ∈ openSegment ℝ p.1 p.2 := by
  have hn := (mem_filter.mp h).2
  unfold Visible at hn
  push Not at hn
  rw [middle,dite_eq_left hn]
  exact hn.choose_spec

lemma triple_strict (h : p ∈ hidden P) :
    R P p.1 < R P (middle P p) ∧ R P (middle P p) < R P p.2 := by
  obtain ⟨hi,_,hx⟩ := mem_pairs.mp (mem_filter.mp h).1
  obtain ⟨hk,hk'⟩ := middle_spec h
  obtain ⟨h₁,h₂,-⟩ := blocker hx hk'
  exact ⟨R_strict hi h₁,R_strict hk h₂⟩

lemma side_mem (left : Bool) (h : p ∈ hidden P) : side P left p ∈ pairs P := by
  obtain ⟨hi,hj,hx⟩ := mem_pairs.mp (mem_filter.mp h).1
  obtain ⟨hk,hk'⟩ := middle_spec h
  obtain ⟨h₁,h₂,-⟩ := blocker hx hk'
  cases left
  · exact mem_pairs.mpr ⟨hk,hj,h₂⟩
  · exact mem_pairs.mpr ⟨hi,hk,h₁⟩

lemma adj_mark (left : Bool) (h : p ∈ hidden P) :
    adj left (tripleMark P p) = pairMark P (side P left p) := by
  obtain ⟨_,_,hx⟩ := mem_pairs.mp (mem_filter.mp h).1
  obtain ⟨h₁,h₂⟩ := blocker_base hx (middle_spec h).2
  cases left <;> simp [pairMark,adj,tripleMark,side,h₁,h₂]

lemma side_card {L : ℕ} (hL : LineBound P L) (left : Bool) (q : Pt × Pt) :
    ((hidden P).filter fun p => side P left p = q).card ≤ L := by
  let f := fun p : Pt × Pt => if left then p.2 else p.1
  refine le_trans (card_le_card_of_injOn f ?_ ?_) (card_block hL q.1 q.2)
  · intro p hp
    obtain ⟨hph,rfl⟩ := mem_filter.mp hp
    obtain ⟨hi,hj,hx⟩ := mem_pairs.mp (mem_filter.mp hph).1
    obtain ⟨h₁,h₂,he⟩ := blocker hx (middle_spec hph).2
    have he' := (intercept_eq_iff hx).mpr rfl
    have s₁ := (intercept_eq_iff h₁).mp he
    have s₂ := (intercept_eq_iff h₂).mp (he'.trans he.symm)
    cases left
    · exact mem_filter.mpr ⟨hi,by simp only [side,f,Bool.false_eq_true,ite_false,s₂,he]⟩
    · exact mem_filter.mpr ⟨hj,by simp only [side,f,ite_true,s₁,he']⟩
  · intro p hp p' hp' e
    have he := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
    cases left <;> simp [side,f] at he e
    · exact Prod.ext e he.2
    · exact Prod.ext he.1 e

lemma pair_count (P : Finset Pt) : (pairs P).card * 2 = P.card * (P.card - 1) := by
  let rev := (P ×ˢ P).filter fun p => X P p.2 < X P p.1
  have hr : rev.card = (pairs P).card := by
    apply card_bij (fun p _ => p.swap)
    · rintro ⟨i,j⟩ hp
      simp [rev] at hp
      exact mem_pairs.mpr ⟨hp.1.2,hp.1.1,hp.2⟩
    · exact fun _ _ _ _ h => Prod.swap_injective h
    · rintro ⟨i,j⟩ h
      obtain ⟨hi,hj,hx⟩ := mem_pairs.mp h
      exact ⟨(j,i),by simp [rev,hi,hj,hx],rfl⟩
  have hu : pairs P ∪ rev = P.offDiag := by
    ext ⟨i,j⟩
    simp only [mem_union,mem_pairs,rev,mem_filter,mem_product,mem_offDiag]
    constructor
    · rintro (⟨hi,hj,hx⟩ | ⟨⟨hi,hj⟩,hx⟩)
      · exact ⟨hi,hj,fun e => hx.ne (congrArg (X P) e)⟩
      · exact ⟨hi,hj,fun e => hx.ne' (congrArg (X P) e)⟩
    · rintro ⟨hi,hj,hne⟩
      rcases lt_or_gt_of_ne (fun e => hne (X_inj hi hj e) : X P i ≠ X P j) with h|h
      · exact .inl ⟨hi,hj,h⟩
      · exact .inr ⟨⟨hi,hj⟩,h⟩
  have hd : Disjoint (pairs P) rev := disjoint_left.mpr fun _ ha hb =>
    (mem_filter.mp ha).2.not_gt (mem_filter.mp hb).2
  have he := card_union_of_disjoint hd
  rw [hu,hr,offDiag_card] at he
  rw [mul_two,← he,Nat.mul_sub,Nat.mul_one]

lemma base_mem (P : Finset Pt) (i j : Pt) :
    base P i j ∈ Set.Icc (0:Pt) (1,1) := by
  let c := fun k => if k ∈ below P i j then (1:ℝ) else 0
  have h : Box P c := by intro k _; unfold c; split <;> simp
  obtain ⟨h₁,h₂⟩ := mass_bounds h
  have h₃ : 0 ≤ height P c := sum_nonneg fun k hk => mul_nonneg (h _ hk).1 (R_pos hk).le
  have h₄ : height P c ≤ ∑ k ∈ P, c k :=
    sum_le_sum fun k hk => mul_le_of_le_one_right (h _ hk).1 (R_le hk)
  by_cases hn : P.card = 0
  · simp [base,massPoint,hn, Set.mem_Icc, Prod.le_def]
  have hp : 0 < (P.card:ℝ) := by positivity
  exact ⟨⟨div_nonneg h₁ hp.le,div_nonneg h₃ hp.le⟩,
    (div_le_one hp).mpr h₂,(div_le_one hp).mpr (h₄.trans h₂)⟩

def pairCube := Set.Icc (0:PairMark) ((1,1),1,1)
def tripleCube := Set.Icc (0:TripleMark) ((1,1),1,1,1)

lemma pair_mem (h : p ∈ pairs P) : pairMark P p ∈ pairCube := by
  obtain ⟨hi,hj,_⟩ := mem_pairs.mp h
  have hb := base_mem P p.1 p.2
  exact ⟨⟨hb.1,(R_pos hi).le,(R_pos hj).le⟩,hb.2,R_le hi,R_le hj⟩

lemma triple_mem (h : p ∈ hidden P) : tripleMark P p ∈ tripleCube := by
  obtain ⟨hi,hj,_⟩ := mem_pairs.mp (mem_filter.mp h).1
  have hk := (middle_spec h).1
  have hb := base_mem P p.1 p.2
  exact ⟨⟨hb.1,(R_pos hi).le,(R_pos hk).le,(R_pos hj).le⟩,hb.2,R_le hi,R_le hk,R_le hj⟩

end
end BLBC.Sweep
