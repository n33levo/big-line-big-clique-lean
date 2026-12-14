import BLBC.Section7.Potentials

/-!
# Global Lipschitz estimates for the second sweep
-/
namespace BLBC.Sweep.Second
open Classical Finset
noncomputable section

variable {P : Finset Pt} {i j k l : Pt} {c d : Pt → ℝ}

lemma subtract_weight (P : Finset Pt) (c d f : Pt → ℝ) (r : ℝ) :
    weighted P d f - weighted P c f - r*((point P d).1-(point P c).1) =
      (∑ k ∈ P, (d k-c k)*(f k-r)) / P.card := weighted_sub _ _ _ _ _

variable (hx₀ : Set.InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square)
include hx₀ hs

lemma cut_abscissa (hm : MovesRight P c d) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, ∀ k ∈ P, 0 ≤ (d k-c k)*(k.1-r) := by
  by_cases h : ∃ i ∈ P, d i < c i
  · obtain ⟨i,hi,h⟩ := h
    obtain ⟨j,hj,_,hl,hr⟩ := pivot (increasing hx₀) hm hi h
    refine ⟨j.1,(hs _ hj).1,fun k hk => ?_⟩
    rcases lt_trichotomy (d k) (c k) with e|e|e
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr e.le) (sub_nonpos.mpr (hl k hk e))
    · simp [e]
    · exact mul_nonneg (sub_nonneg.mpr e.le) (sub_nonneg.mpr (hr k hk e).le)
  push Not at h
  exact ⟨0,⟨le_rfl,zero_le_one⟩,fun k hk =>
    mul_nonneg (sub_nonneg.mpr (h _ hk)) (sub_nonneg.mpr (hs _ hk).1.1)⟩

lemma weight_lipschitz (hm : MovesRight P c d) (f : ℝ → ℝ)
    {K C : ℝ} (hK : 0 ≤ K)
    (hf : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, |f a-f b| ≤ K*|a-b|)
    (hb : ∀ a ∈ Set.Icc (0:ℝ) 1, |f a| ≤ C) :
    |weighted P d (f ∘ Prod.fst) - weighted P c (f ∘ Prod.fst)| ≤
      (C + 2*K) * dist (point P d) (point P c) := by
  obtain ⟨r,hr,hsep⟩ := cut_abscissa hx₀ hs hm
  let x := point P d
  let y := point P c
  let δ := dist x y
  have h₁ : |x.1-y.1| ≤ δ := by rw [← Real.dist_eq]; exact le_max_left _ _
  have h₂ : |x.2-y.2| ≤ δ := by rw [← Real.dist_eq]; exact le_max_right _ _
  have hcorr : |weighted P d (f ∘ Prod.fst) - weighted P c (f ∘ Prod.fst) - f r * (x.1-y.1)| ≤
      K * (x.2-y.2 - r*(x.1-y.1)) := by
    rw [subtract_weight P c d _ (f r),show x.2-y.2-r*(x.1-y.1) =
        (∑ k ∈ P, (d k-c k)*(k.1-r)) / P.card from subtract_weight P c d Prod.fst r,
      abs_div,abs_of_nonneg (Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card),← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [abs_mul]
    calc
      _ ≤ |d k-c k| * (K * |k.1-r|) := mul_le_mul_of_nonneg_left
        (hf _ (hs _ hk).1 _ hr) (abs_nonneg _)
      _ = _ := by rw [mul_left_comm,← abs_mul,abs_of_nonneg (hsep k hk)]
  have ha : |r * (x.1-y.1)| ≤ δ := by
    rw [abs_mul,abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans h₁
  have h₃ : x.2-y.2-r*(x.1-y.1) ≤ 2*δ := by
    linarith [(abs_le.mp ha).1,(abs_le.mp h₂).2]
  have h₄ : |f r * (x.1-y.1)| ≤ C*δ := by
    rw [abs_mul]
    exact mul_le_mul (hb _ hr) h₁ (abs_nonneg _) ((abs_nonneg _).trans (hb _ hr))
  have ht := abs_sub_le (weighted P d (f ∘ Prod.fst) - weighted P c (f ∘ Prod.fst)) (f r * (x.1-y.1)) 0
  simp only [sub_zero] at ht
  refine ht.trans ((add_le_add (hcorr.trans (mul_le_mul_of_nonneg_left h₃ hK)) h₄).trans ?_)
  change K*(2*δ) + C*δ ≤ (C+2*K)*δ
  exact le_of_eq (by ring)

/-- Uniform Lipschitz control even across shared edges and very thin tiles. -/
theorem potential_lipschitz (hn : 2 ≤ P.card) (f : ℝ → ℝ)
    {K C : ℝ} (hK : 0 ≤ K)
    (hf : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, |f a-f b| ≤ K*|a-b|)
    (hb : ∀ a ∈ Set.Icc (0:ℝ) 1, |f a| ≤ C)
    {x y : Pt} (hx : x ∈ polygon P) (hy : y ∈ polygon P) :
    |potential P f x - potential P f y| ≤ (C + 2*K) * dist x y := by
  obtain ⟨_,_,c,hc,rfl⟩ := (tiling hx₀ hn x).mp hx
  obtain ⟨_,_,d,hd,rfl⟩ := (tiling hx₀ hn y).mp hy
  rw [potential_eq hx₀ hc,potential_eq hx₀ hd]
  rcases hc.compare hd with hm|hm
  · rw [dist_comm,abs_sub_comm]
    exact weight_lipschitz hx₀ hs hm f hK hf hb
  · exact weight_lipschitz hx₀ hs hm f hK hf hb

end
end BLBC.Sweep.Second
