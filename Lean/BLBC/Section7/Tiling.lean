import BLBC.Section7.Height

/-!
# The second zonogon, with steps (1, xᵢ)/n
-/
namespace BLBC.Sweep.Second
open Classical Finset
noncomputable section

variable {P : Finset Pt} {i j k l m : Pt} {c d : Pt → ℝ}

def point (P : Finset Pt) (c : Pt → ℝ) : Pt :=
  ((∑ i ∈ P, c i) / P.card, (∑ i ∈ P, c i*i.1) / P.card)
def polygon (P : Finset Pt) : Set Pt := {p | ∃ c, Box P c ∧ point P c = p}
def cell (P : Finset Pt) (i j : Pt) : Set Pt := {p | ∃ c, OnTile P i j c ∧ point P c = p}
def origin (P : Finset Pt) (i j : Pt) := point P (fun k => if k ∈ below P i j then 1 else 0)

lemma point_eq (h : ∀ i ∈ P, c i = d i) : point P c = point P d :=
  Prod.ext (congrArg (· / (P.card:ℝ)) (sum_congr rfl h)) (congrArg (· / (P.card:ℝ))
    (sum_congr rfl fun i hi => congrArg (· * i.1) (h _ hi)))

lemma origin_blocker (h : X P i < X P j) (hk : k ∈ openSegment ℝ i j) :
    origin P i k = origin P i j ∧ origin P k j = origin P i j := by
  obtain ⟨hik,hkj,he⟩ := blocker h hk
  have h₁ := (intercept_eq_iff hik).mp he
  have h₂ := (intercept_eq_iff hkj).mp (((intercept_eq_iff h).mpr rfl).trans he.symm)
  unfold origin below
  rw [h₁,h₂,he]
  exact ⟨rfl,rfl⟩

variable (hx : Set.InjOn Prod.fst (P : Set Pt))
include hx

lemma increasing : ∀ i ∈ P, ∀ j ∈ P, X P i < X P j → i.1 < j.1 := by
  simp only [X_true hx]
  exact fun _ _ _ _ h => h

theorem tiling (hn : 2 ≤ P.card) (p : Pt) :
    p ∈ polygon P ↔ ∃ i j, p ∈ cell P i j := by
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨t,_,d,hd,hg,he,hh⟩ := cover Prod.fst (increasing hx) hn hc
    obtain ⟨i,hi,hcut⟩ := cut_exists (card_pos.mp (by omega)) hd hg
    obtain ⟨j,k,hjk⟩ := hcut.to_tile hn hi hd
    refine ⟨j,k,d,hjk,?_⟩
    unfold point
    unfold total at hh
    rw [he,hh]
  · rintro ⟨i,j,c,hc,rfl⟩
    exact ⟨_,hc.2.1,rfl⟩

lemma unique_right (hm : MovesRight P c d) (e : point P c = point P d)
    (hi : i ∈ P) : c i = d i := by
  have hn : (P.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨i,hi⟩).ne'
  simp only [point,Prod.mk.injEq,div_left_inj₀ hn] at e
  have h₁ : ∀ k ∈ P, c k ≤ d k := by
    intro k hk
    exact le_of_not_gt fun h => e.2.not_lt (total_strict (increasing hx) hm e.1 hk h)
  exact (h₁ _ hi).eq_of_not_lt fun h => e.1.not_lt (sum_lt_sum h₁ ⟨i,hi,h⟩)

theorem unique_coeff (hc : OnTile P i j c) (hd : OnTile P l m d)
    (e : point P c = point P d) (hk : k ∈ P) : c k = d k := by
  rcases hc.compare hd with h|h
  · exact unique_right hx h e hk
  · exact (unique_right hx h e.symm hk).symm

theorem exclusive (hc : OnTile P i j c) (hd : OnTile P l m d)
    (e : point P c = point P d) (hi : c i ∈ Set.Ioo (0:ℝ) 1)
    (hj : c j ∈ Set.Ioo (0:ℝ) 1) : (i,j) = (l,m) := by
  have h : ∀ k ∈ P, c k = d k := fun _ => unique_coeff hx hc hd e
  exact hc.exclusive hd (Prod.ext (congrArg (· / (P.card:ℝ)) (sum_congr rfl h))
    (congrArg (· / (P.card:ℝ)) (sum_congr rfl fun k hk =>
      congrArg (· * R P k) (h _ hk)))) hi hj

end
end BLBC.Sweep.Second
