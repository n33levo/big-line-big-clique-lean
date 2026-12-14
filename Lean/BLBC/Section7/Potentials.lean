import BLBC.Section7.Tiling

/-!
# Weighted prefix potentials of the true-abscissa sweep
-/
namespace BLBC.Sweep.Second
open Classical Finset MeasureTheory Topology Filter
noncomputable section

variable {P : Finset Pt} {i j l m : Pt} {c d : Pt → ℝ} {x y : Pt}

def represents (P : Finset Pt) (x : Pt) (c : Pt → ℝ) :=
  (∃ i j, OnTile P i j c) ∧ point P c = x

def coefficients (P : Finset Pt) (x : Pt) : Pt → ℝ :=
  if h : ∃ c, represents P x c then h.choose else fun _ => 0

/-- The continuous weighted prefix on the polygon, extended by zero off it. -/
def potential (P : Finset Pt) (f : ℝ → ℝ) (x : Pt) : ℝ :=
  weighted P (coefficients P x) (f ∘ Prod.fst)

lemma represents.choose (hc : represents P x c) : represents P x (coefficients P x) := by
  have h : ∃ c, represents P x c := ⟨_,hc⟩
  rw [coefficients,dite_eq_left h]
  exact h.choose_spec

variable (hx₀ : Set.InjOn Prod.fst (P : Set Pt))
include hx₀

lemma represents.unique (hc : represents P x c) (hd : represents P x d) (hi : i ∈ P) :
    c i = d i := by
  obtain ⟨⟨_,_,h₁⟩,e₁⟩ := hc
  obtain ⟨⟨_,_,h₂⟩,e₂⟩ := hd
  exact unique_coeff hx₀ h₁ h₂ (e₁.trans e₂.symm) hi

lemma potential_eq (hc : OnTile P i j c) (f : ℝ → ℝ) :
    potential P f (point P c) = weighted P c (f ∘ Prod.fst) := by
  have h : represents P (point P c) c := ⟨⟨i,j,hc⟩,rfl⟩
  exact congrArg (· / (P.card:ℝ)) (sum_congr rfl fun k hk =>
    congrArg (· * (f ∘ Prod.fst) k) (represents.unique hx₀ h.choose h hk))

lemma potential_coordinates (hn : 2 ≤ P.card) (hx : x ∈ polygon P) :
    potential P (fun _ => 1) x = x.1 ∧ potential P id x = x.2 := by
  obtain ⟨i,j,c,hc,rfl⟩ := (tiling hx₀ hn x).mp hx
  rw [potential_eq hx₀ hc,potential_eq hx₀ hc]
  simp [weighted,point]

theorem potential_mark (hs : ∀ p ∈ P, p ∈ square) {L : ℕ} (hL : LineBound P L) (hx : x ∈ cell P i j)
    (f : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ r ∈ Set.Icc (0:ℝ) 1, |f r| ≤ C) :
    |potential P f x - (∑ k ∈ below P i j, f (Prod.fst k)) / P.card| ≤ L * C / P.card := by
  obtain ⟨c,hc,rfl⟩ := hx
  rw [potential_eq hx₀ hc]
  have h := hc.weight_bound hL (f := f ∘ Prod.fst) hC (fun k hk => hf _ (hs _ hk).1)
  have he : weighted P (fun k => if k ∈ below P i j then 1 else 0) (f ∘ Prod.fst) =
      (∑ k ∈ below P i j, f (Prod.fst k)) / P.card := by
    simp only [weighted,Function.comp_apply,ite_mul,one_mul,zero_mul,← sum_filter]
    rw [filter_mem_eq_inter,inter_eq_right.mpr (show below P i j ⊆ P from filter_subset _ _)]
  rwa [he] at h

def gradient (f : ℝ → ℝ) (i j : Pt) : Pt :=
  tileGrad (Prod.fst i) (Prod.fst j) (f (Prod.fst i)) (f (Prod.fst j))

/-- On the entire closed tile the increment is given by the manuscript's gradient. -/
theorem potential_affine (hx : x ∈ cell P i j) (hy : y ∈ cell P i j) (f : ℝ → ℝ) :
    potential P f x - potential P f y = evalGrad (gradient f i j) (x-y) := by
  obtain ⟨c,hc,rfl⟩ := hx
  obtain ⟨d,hd,rfl⟩ := hy
  have hr := increasing hx₀ _ (mem_pairs.mp hc.1).1 _ (mem_pairs.mp hc.1).2.1 (mem_pairs.mp hc.1).2.2
  obtain ⟨h₁,h₂⟩ := tileGrad_spec (fx := f (Prod.fst i)) (fy := f (Prod.fst j)) hr
  have hu := hc.diff hd (fun _ => 1)
  simp only [mul_one] at hu
  rw [potential_eq hx₀ hc,potential_eq hx₀ hd,evalGrad_apply]
  simp only [weighted,point,Prod.fst_sub,Prod.snd_sub,← sub_div,hu,hc.diff hd,Function.comp_apply]
  unfold gradient
  linear_combination -(c i - d i) / (P.card:ℝ) * h₁ - (c j - d j) / (P.card:ℝ) * h₂

theorem potential_deriv (hx : x ∈ interior (cell P i j)) (f : ℝ → ℝ) :
    HasFDerivAt (potential P f) (evalGrad (gradient f i j)) x := by
  let g := evalGrad (gradient f i j)
  have h : HasFDerivAt (fun y => g y + (potential P f x - g x)) g x :=
    g.hasFDerivAt.add_const _
  apply h.congr_of_eventuallyEq
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  have he := potential_affine hx₀ hy (interior_subset hx) f
  rw [map_sub] at he
  unfold g
  linarith

lemma partials_eq (hx : x ∈ interior (cell P i j)) (f : ℝ → ℝ) :
    partials (potential P f) x = gradient f i j := by
  simp [partials,(potential_deriv hx₀ hx f).fderiv,evalGrad_apply]

theorem potential_det (hx : x ∈ interior (cell P i j)) (f g : ℝ → ℝ) :
    det2 (partials (potential P f) x) (partials (potential P g) x) =
      (f (Prod.fst i) * g (Prod.fst j) - f (Prod.fst j) * g (Prod.fst i)) / (Prod.fst j - Prod.fst i) := by
  obtain ⟨_,hc,_⟩ := (show x ∈ cell P i j from interior_subset hx)
  rw [partials_eq hx₀ hx,partials_eq hx₀ hx]
  exact det2_tileGrad (increasing hx₀ _ (mem_pairs.mp hc.1).1 _ (mem_pairs.mp hc.1).2.1 (mem_pairs.mp hc.1).2.2)

end
end BLBC.Sweep.Second
