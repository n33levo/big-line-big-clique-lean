import BLBC.Section4.Identity
import BLBC.Section5.Tile
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Weighted prefixes and their actual derivatives on the sweep
-/
namespace BLBC.Sweep
open Classical Finset MeasureTheory Topology Filter
noncomputable section

variable {P : Finset Pt} {i j l m : Pt} {c d : Pt → ℝ} {x y : Pt}

def represents (P : Finset Pt) (x : Pt) (c : Pt → ℝ) :=
  (∃ i j, OnTile P i j c) ∧ massPoint P c = x

def coefficients (P : Finset Pt) (x : Pt) : Pt → ℝ :=
  if h : ∃ c, represents P x c then h.choose else fun _ => 0

/-- The continuous weighted prefix on the polygon, extended by zero off it. -/
def potential (P : Finset Pt) (f : ℝ → ℝ) (x : Pt) : ℝ :=
  weighted P (coefficients P x) (f ∘ R P)

lemma represents.choose (hc : represents P x c) : represents P x (coefficients P x) := by
  have h : ∃ c, represents P x c := ⟨_,hc⟩
  rw [coefficients,dite_eq_left h]
  exact h.choose_spec

lemma represents.unique (hc : represents P x c) (hd : represents P x d) (hi : i ∈ P) :
    c i = d i := by
  obtain ⟨⟨_,_,h₁⟩,e₁⟩ := hc
  obtain ⟨⟨_,_,h₂⟩,e₂⟩ := hd
  exact h₁.unique h₂ (e₁.trans e₂.symm) hi

lemma OnTile.potential_eq (hc : OnTile P i j c) (f : ℝ → ℝ) :
    potential P f (massPoint P c) = weighted P c (f ∘ R P) := by
  have h : represents P (massPoint P c) c := ⟨⟨i,j,hc⟩,rfl⟩
  exact congrArg (· / (P.card:ℝ)) (sum_congr rfl fun k hk =>
    congrArg (· * (f ∘ R P) k) (h.choose.unique h hk))

lemma potential_coordinates (hn : 2 ≤ P.card) (hx : x ∈ zonogon P) :
    potential P (fun _ => 1) x = x.1 ∧ potential P id x = x.2 := by
  obtain ⟨i,j,c,hc,rfl⟩ := (tiling hn x).mp hx
  rw [hc.potential_eq,hc.potential_eq]
  simp [weighted,massPoint]

theorem potential_mark {L : ℕ} (hL : LineBound P L) (hx : x ∈ tile P i j)
    (f : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ r ∈ Set.Icc (0:ℝ) 1, |f r| ≤ C) :
    |potential P f x - (∑ k ∈ below P i j, f (R P k)) / P.card| ≤ L * C / P.card := by
  obtain ⟨c,hc,rfl⟩ := hx
  rw [hc.potential_eq]
  have h := hc.weight_bound hL (f := f ∘ R P) hC (fun k hk => hf _ ⟨(R_pos hk).le,R_le hk⟩)
  have he : weighted P (fun k => if k ∈ below P i j then 1 else 0) (f ∘ R P) =
      (∑ k ∈ below P i j, f (R P k)) / P.card := by
    simp only [weighted,Function.comp_apply,ite_mul,one_mul,zero_mul,← sum_filter]
    rw [filter_mem_eq_inter,inter_eq_right.mpr (show below P i j ⊆ P from filter_subset _ _)]
  rwa [he] at h

/-- A single strict cut avoiding every label realizes the mark for all tests. -/
theorem strict_cut (P : Finset Pt) (i j : Pt) :
    ∃ a b : ℝ, (∀ k ∈ P, intercept P a k ≠ b) ∧
      below P i j = P.filter (fun k => intercept P a k < b) := by
  let a := slope P i j
  let S := below P i j
  rcases S.eq_empty_or_nonempty with h|h
  · have he (k : Pt) (hk : k ∈ P) : intercept P a i ≤ intercept P a k := by
      by_contra! hn
      have hmem : k ∈ S := mem_filter.mpr ⟨hk,hn⟩
      simp [h] at hmem
    refine ⟨a,intercept P a i - 1,fun k hk => by linarith [he k hk],?_⟩
    exact h.trans (filter_eq_empty_iff.mpr fun k hk => by linarith [he k hk]).symm
  obtain ⟨p,hp,hmax⟩ := S.exists_max_image (intercept P a) h
  obtain ⟨b,hb,hb'⟩ := exists_between (show intercept P a p < intercept P a i from (mem_filter.mp hp).2)
  have he (k : Pt) (hk : k ∈ P) (he' : intercept P a k ≤ b) : intercept P a k < b :=
    (hmax k (mem_filter.mpr ⟨hk,he'.trans_lt hb'⟩)).trans_lt hb
  refine ⟨a,b,fun k hk e => (he k hk e.le).ne e,?_⟩
  exact Subset.antisymm (fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1,
    (hmax _ hk).trans_lt hb⟩) (fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1,
    (mem_filter.mp hk).2.trans hb'⟩)

def gradient (P : Finset Pt) (f : ℝ → ℝ) (i j : Pt) : Pt :=
  tileGrad (R P i) (R P j) (f (R P i)) (f (R P j))

def evalGrad (g : Pt) : Pt →L[ℝ] ℝ :=
  g.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + g.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma evalGrad_apply (g x : Pt) : evalGrad g x = g.1*x.1 + g.2*x.2 := by
  simp [evalGrad]

/-- On the entire closed tile the increment is given by the manuscript's gradient. -/
theorem potential_affine (hx : x ∈ tile P i j) (hy : y ∈ tile P i j) (f : ℝ → ℝ) :
    potential P f x - potential P f y = evalGrad (gradient P f i j) (x-y) := by
  obtain ⟨c,hc,rfl⟩ := hx
  obtain ⟨d,hd,rfl⟩ := hy
  have hr := R_strict (mem_pairs.mp hc.1).1 (mem_pairs.mp hc.1).2.2
  obtain ⟨h₁,h₂⟩ := tileGrad_spec (fx := f (R P i)) (fy := f (R P j)) hr
  have hu := hc.diff hd (fun _ => 1)
  simp only [mul_one] at hu
  rw [hc.potential_eq,hd.potential_eq,evalGrad_apply]
  simp only [weighted,massPoint,Prod.fst_sub,Prod.snd_sub,← sub_div,hu,hc.diff hd,Function.comp_apply]
  unfold gradient
  linear_combination -(c i - d i) / (P.card:ℝ) * h₁ - (c j - d j) / (P.card:ℝ) * h₂

theorem potential_deriv (hx : x ∈ interior (tile P i j)) (f : ℝ → ℝ) :
    HasFDerivAt (potential P f) (evalGrad (gradient P f i j)) x := by
  let g := evalGrad (gradient P f i j)
  have h : HasFDerivAt (fun y => g y + (potential P f x - g x)) g x :=
    g.hasFDerivAt.add_const _
  apply h.congr_of_eventuallyEq
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  have he := potential_affine hy (interior_subset hx) f
  rw [map_sub] at he
  unfold g
  linarith

/-- Coordinates of the actual Fréchet derivative. -/
def partials (U : Pt → ℝ) (x : Pt) : Pt := (fderiv ℝ U x (1,0), fderiv ℝ U x (0,1))

lemma partials_eq (hx : x ∈ interior (tile P i j)) (f : ℝ → ℝ) :
    partials (potential P f) x = gradient P f i j := by
  simp [partials,(potential_deriv hx f).fderiv,evalGrad_apply]

theorem potential_det (hx : x ∈ interior (tile P i j)) (f g : ℝ → ℝ) :
    det2 (partials (potential P f) x) (partials (potential P g) x) =
      (f (R P i) * g (R P j) - f (R P j) * g (R P i)) / (R P j - R P i) := by
  obtain ⟨_,hc,_⟩ := (show x ∈ tile P i j from interior_subset hx)
  rw [partials_eq hx,partials_eq hx]
  exact det2_tileGrad (R_strict (mem_pairs.mp hc.1).1 (mem_pairs.mp hc.1).2.2)

end
end BLBC.Sweep
