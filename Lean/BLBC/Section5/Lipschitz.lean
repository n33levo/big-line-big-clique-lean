import BLBC.Section5.Prefix

/-!
# A direct global Lipschitz estimate

Between two cuts, all labels losing weight are to the left of all labels
gaining weight, or vice versa. Subtracting the test at a separating rank
bounds the difference of weighted prefixes by the two coordinate differences.
-/
namespace BLBC.Sweep
open Classical Finset
noncomputable section

variable {P : Finset Pt} {i j k l : Pt} {c d : Pt → ℝ}

lemma OnTile.compare (hc : OnTile P i j c) (hd : OnTile P k l d) :
    MovesRight P c d ∨ MovesRight P d c := by
  rcases lt_trichotomy (event P (i,j)) (event P (k,l)) with h|h|h
  · exact .inl (moves_right hc.2.1 hd.2.1 hc.2.2.greedy hd.2.2.greedy h)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (event_inj hc.1 hd.1 h)
    have he : ∀ p ∈ P, c p ≠ d p → p = i ∨ p = j := by
      intro p hp hn
      by_contra! h'
      exact hn ((hc.fixed hp h'.1 h'.2).trans (hd.fixed hp h'.1 h'.2).symm)
    have hx := (mem_pairs.mp hc.1).2.2
    rcases le_total (d i) (c i) with h|h
    · left
      intro p hp q hq hp' hq'
      rcases he q hq hq'.ne with rfl|rfl
      · exact (h.not_gt hq').elim
      rcases he p hp hp'.ne' with rfl|rfl
      · exact hx
      · exact (hp'.not_gt hq').elim
    · right
      intro p hp q hq hp' hq'
      rcases he q hq hq'.ne' with rfl|rfl
      · exact (h.not_gt hq').elim
      rcases he p hp hp'.ne with rfl|rfl
      · exact hx
      · exact (hp'.not_gt hq').elim
  · exact .inr (moves_right hd.2.1 hc.2.1 hd.2.2.greedy hc.2.2.greedy h)

lemma MovesRight.cut_rank (hm : MovesRight P c d) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, ∀ k ∈ P, 0 ≤ (d k-c k)*(R P k-r) := by
  by_cases h : ∃ i ∈ P, d i < c i
  · obtain ⟨i,hi,h⟩ := h
    obtain ⟨j,hj,_,hl,hr⟩ := hm.pivot hi h
    refine ⟨R P j,⟨(R_pos hj).le,R_le hj⟩,fun k hk => ?_⟩
    rcases lt_trichotomy (d k) (c k) with e|e|e
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr e.le) (sub_nonpos.mpr (hl k hk e))
    · simp [e]
    · exact mul_nonneg (sub_nonneg.mpr e.le) (sub_nonneg.mpr (hr k hk e).le)
  push Not at h
  exact ⟨0,⟨le_rfl,zero_le_one⟩,fun k hk =>
    mul_nonneg (sub_nonneg.mpr (h _ hk)) (sub_nonneg.mpr (R_pos hk).le)⟩

lemma weighted_sub (P : Finset Pt) (c d f : Pt → ℝ) (r : ℝ) :
    weighted P d f - weighted P c f - r*((massPoint P d).1-(massPoint P c).1) =
      (∑ k ∈ P, (d k-c k)*(f k-r)) / P.card := by
  simp only [weighted,massPoint,sub_mul,mul_sub,sum_sub_distrib,← sum_mul]
  ring

lemma MovesRight.weight_lipschitz (hm : MovesRight P c d) (f : ℝ → ℝ)
    {K C : ℝ} (hK : 0 ≤ K)
    (hf : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, |f a-f b| ≤ K*|a-b|)
    (hb : ∀ a ∈ Set.Icc (0:ℝ) 1, |f a| ≤ C) :
    |weighted P d (f ∘ R P) - weighted P c (f ∘ R P)| ≤
      (C + 2*K) * dist (massPoint P d) (massPoint P c) := by
  obtain ⟨r,hr,hsep⟩ := hm.cut_rank
  let x := massPoint P d
  let y := massPoint P c
  let δ := dist x y
  have h₁ : |x.1-y.1| ≤ δ := by rw [← Real.dist_eq]; exact le_max_left _ _
  have h₂ : |x.2-y.2| ≤ δ := by rw [← Real.dist_eq]; exact le_max_right _ _
  have hcorr : |weighted P d (f ∘ R P) - weighted P c (f ∘ R P) - f r * (x.1-y.1)| ≤
      K * (x.2-y.2 - r*(x.1-y.1)) := by
    rw [weighted_sub P c d _ (f r),show x.2-y.2-r*(x.1-y.1) =
        (∑ k ∈ P, (d k-c k)*(R P k-r)) / P.card from weighted_sub _ _ _ _ _,
      abs_div,abs_of_nonneg (Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card),← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [abs_mul]
    calc
      _ ≤ |d k-c k| * (K * |R P k-r|) := mul_le_mul_of_nonneg_left
        (hf _ ⟨(R_pos hk).le,R_le hk⟩ _ hr) (abs_nonneg _)
      _ = _ := by rw [mul_left_comm,← abs_mul,abs_of_nonneg (hsep k hk)]
  have ha : |r * (x.1-y.1)| ≤ δ := by
    rw [abs_mul,abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans h₁
  have h₃ : x.2-y.2-r*(x.1-y.1) ≤ 2*δ := by
    linarith [(abs_le.mp ha).1,(abs_le.mp h₂).2]
  have h₄ : |f r * (x.1-y.1)| ≤ C*δ := by
    rw [abs_mul]
    exact mul_le_mul (hb _ hr) h₁ (abs_nonneg _) ((abs_nonneg _).trans (hb _ hr))
  have ht := abs_sub_le (weighted P d (f ∘ R P) - weighted P c (f ∘ R P)) (f r * (x.1-y.1)) 0
  simp only [sub_zero] at ht
  refine ht.trans ((add_le_add (hcorr.trans (mul_le_mul_of_nonneg_left h₃ hK)) h₄).trans ?_)
  change K*(2*δ) + C*δ ≤ (C+2*K)*δ
  exact le_of_eq (by ring)

/-- Uniform Lipschitz control even across shared edges and very thin tiles. -/
theorem potential_lipschitz (hn : 2 ≤ P.card) (f : ℝ → ℝ)
    {K C : ℝ} (hK : 0 ≤ K)
    (hf : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, |f a-f b| ≤ K*|a-b|)
    (hb : ∀ a ∈ Set.Icc (0:ℝ) 1, |f a| ≤ C)
    {x y : Pt} (hx : x ∈ zonogon P) (hy : y ∈ zonogon P) :
    |potential P f x - potential P f y| ≤ (C + 2*K) * dist x y := by
  obtain ⟨_,_,c,hc,rfl⟩ := (tiling hn x).mp hx
  obtain ⟨_,_,d,hd,rfl⟩ := (tiling hn y).mp hy
  rw [hc.potential_eq,hd.potential_eq]
  rcases hc.compare hd with hm|hm
  · rw [dist_comm,abs_sub_comm]
    exact hm.weight_lipschitz f hK hf hb
  · exact hm.weight_lipschitz f hK hf hb

end
end BLBC.Sweep
