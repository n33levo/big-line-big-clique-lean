import Paper.Extra.Convex

/-! Pages 10 and 19. Start with (6.2) on each closed tile and use
convexity of the two zonogons to get the global constants. -/
namespace BLBC.Sweep.Paper
open Set
noncomputable section
set_option maxHeartbeats 900000

open Second Finset in
private lemma early_convex (P : Finset Pt) : Convex ℝ (polygon P) := by
  rintro _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩ a b ha hb hab
  refine ⟨fun i => a*c i + b*d i,fun i hi => ?_,?_⟩
  · exact ⟨add_nonneg (mul_nonneg ha (hc _ hi).1) (mul_nonneg hb (hd _ hi).1),
      (add_le_add (mul_le_of_le_one_right ha (hc _ hi).2)
        (mul_le_of_le_one_right hb (hd _ hi).2)).trans hab.le⟩
  ext <;> simp only [point,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum] <;> ring


variable {P : Finset Pt} {f : ℝ → ℝ} {K C : ℝ} {x y : Pt}
  (hK : 0 ≤ K)
  (hf : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, |f a-f b| ≤ K*|a-b|)
  (hb : ∀ a ∈ Set.Icc (0:ℝ) 1, |f a| ≤ C)
include hK hf hb

private lemma tile_bound {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (h : a < b)
    (hb' : b ∈ Icc (0:ℝ) 1) (x y : Pt) :
    |evalGrad (tileGrad a b (f a) (f b)) (x-y)| ≤ (C+2*K) * dist x y := by
  have h₁ := hf b hb' a ha
  rw [abs_of_pos (sub_pos.mpr h)] at h₁
  obtain ⟨h₂,h₃⟩ := tileGrad_bound h ha.1 hb'.2 h₁ (hb _ ha)
  have hx : |x.1-y.1| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_left _ _
  have hy : |x.2-y.2| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_right _ _
  rw [evalGrad_apply, Prod.fst_sub, Prod.snd_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h₃ hx (abs_nonneg _) ((abs_nonneg _).trans h₃))
    (mul_le_mul h₂ hy (abs_nonneg _) hK)).trans (le_of_eq (by ring))

theorem rank_bound (hn : 2 ≤ P.card) (hx : x ∈ zonogon P) (hy : y ∈ zonogon P) :
    |potential P f x - potential P f y| ≤ (C+2*K) * dist x y := by
  have hC := (abs_nonneg _).trans (hb 0 (left_mem_Icc.mpr zero_le_one))
  refine glue (pairs P) (fun p => tile P p.1 p.2) (zonogon_convex P) (by positivity)
    (fun _ hp => (tile_compact hp).isClosed) ?_ ?_ hx hy
  · intro z hz
    obtain ⟨i,j,h⟩ := (tiling hn z).mp hz
    exact ⟨(i,j),h.choose_spec.1.1,h⟩
  · intro p hp w hw z hz
    obtain ⟨hi,hj,hr⟩ := mem_pairs.mp hp
    rw [potential_affine hw hz]
    exact tile_bound hK hf hb ⟨(R_pos hi).le,R_le hi⟩ (R_strict hi hr) ⟨(R_pos hj).le,R_le hj⟩ _ _

theorem abscissa_bound (hi : InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square)
    (hn : 2 ≤ P.card) (hx : x ∈ Second.polygon P) (hy : y ∈ Second.polygon P) :
    |Second.potential P f x - Second.potential P f y| ≤ (C+2*K) * dist x y := by
  have hC := (abs_nonneg _).trans (hb 0 (left_mem_Icc.mpr zero_le_one))
  refine glue (pairs P) (fun p => Second.cell P p.1 p.2) (early_convex P)
    (by positivity) (fun _ hp => (Second.cell_compact hp).isClosed) ?_ ?_ hx hy
  · intro z hz
    obtain ⟨i,j,h⟩ := (Second.tiling hi hn z).mp hz
    exact ⟨(i,j),h.choose_spec.1.1,h⟩
  · intro p hp w hw z hz
    obtain ⟨hi',hj,hr⟩ := mem_pairs.mp hp
    rw [Second.potential_affine hi hw hz]
    exact tile_bound hK hf hb (hs _ hi').1 (Second.increasing hi _ hi' _ hj hr) (hs _ hj).1 _ _

end
end BLBC.Sweep.Paper
