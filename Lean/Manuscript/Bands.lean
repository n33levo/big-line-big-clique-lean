import Manuscript.Terminal

/-! Freeze a continuous abscissa test in each partner interval.
The weighted estimate is applied on each interval in slope order. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

variable {P : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {ε : ℝ} {f : C(Ends,ℝ)}

open BLBC.Sweep.Manuscript.First

def coeff (P : Finset Pt) (f : C(Ends,ℝ)) (B : ℕ) (ε : ℝ) (l : Index) :=
  f (abscissas l) - owed P f B ε l

lemma weighted_band (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ x ∈ P, x ∈ square)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P Del)
    (hi : i ∈ P) (hp : 0 < p) (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ 1)
    (ho : oscillates f p ε) (W : Pt → ℝ) (hn : ∀ x, 0 ≤ W x)
    {M K : ℝ} (hM : 0 ≤ M) (ht : ∀ x, W x ≤ M) (hk : 0 ≤ K)
    (hl : ∀ x y, dist (W x) (W y) ≤ K * dist x y) (r : ℕ × ℕ) :
    (∑ j ∈ band P 0 p i r, W (Second.origin P i j) * coeff P f B ε (i,j)) ≤
       B * (1 + (Δ:ℝ)) * (M + K * Real.sqrt 2) := by
  let S := band P 0 p i r
  let w := fun j => W (Second.origin P i j)
  let C := B * (1 + (Δ:ℝ)) * (M + K * Real.sqrt 2)
  have hc : 0 ≤ C := by unfold C; positivity
  rcases S.eq_empty_or_nonempty with h|h
  · rw [show band P 0 p i r = ∅ from h,sum_empty]
    exact hc
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image S (fun j => f (abscissas (i,j))) h
  let c := f (abscissas (i,u))
  have hw : (∑ j ∈ S, w j) ≤ B * (∑ j ∈ S, if ¬ Visible P i j then w j else 0) + C := by
    have h₁ (x) (hx : x ∈ P) : x.1 ∈ Set.Icc (0:ℝ) 1 := (hs x hx).1
    have h₂ := BLBC.Sweep.Manuscript.weighted_top hB hb ha hi (band_closed P 0 p i r)
      (fun _ hj => (mem_filter.mp (mem_filter.mp hj).1).2) (step P Prod.fst) (step_norm h₁) W hn hM ht hk hl
    simpa only [mark_eq,origin_under,Second.point,w,S,C] using h₂
  have h₀ : 0 ≤ c := hf _
  calc
    _ ≤ ∑ j ∈ S, (w j * c - B * (if ¬ Visible P i j then w j else 0) * c) := by
      refine sum_le_sum fun j hj => ?_
      have hosc := ho _ _ (abscissas_dist hx hs (mem_filter.mp (mem_filter.mp hj).1).1
        (mem_filter.mp (mem_filter.mp hu).1).1 hp
        ((mem_filter.mp hj).2.trans (mem_filter.mp hu).2.symm))
      rw [Real.dist_eq,abs_lt] at hosc
      have h₁ : f (abscissas (i,j)) ≤ c + ε := by unfold c; linarith
      have h₂ : c ≤ f (abscissas (i,j)) := hmin _ hj
      have hwj : 0 ≤ w j := hn _
      change w j * (f _ - _) ≤ _
      simp only [owed]
      split
      · have h₃ := mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ B by positivity)
        linarith [mul_le_mul_of_nonneg_left (show f (abscissas (i,j)) -
          (B * f (abscissas (i,j)) + ε) ≤ c - B*c by linarith) hwj]
      · linarith [mul_le_mul_of_nonneg_left h₁ hwj]
    _ = ((∑ j ∈ S, w j) - B * (∑ j ∈ S, if ¬ Visible P i j then w j else 0)) * c := by
      rw [sum_sub_distrib,← sum_mul,← sum_mul,← mul_sum,sub_mul]
    _ ≤ C * c := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr hw) h₀
    _ ≤ C := mul_le_of_le_one_right hc (hf' _)

theorem weighted_pairs (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ x ∈ P, x ∈ square)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P Del)
    (hp : 0 < p) (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ 1) (ho : oscillates f p ε)
    (W : Pt → ℝ) (hn : ∀ x, 0 ≤ W x)
    {M K : ℝ} (hM : 0 ≤ M) (ht : ∀ x, W x ≤ M) (hk : 0 ≤ K)
    (hl : ∀ x y, dist (W x) (W y) ≤ K * dist x y) :
    (∑ l ∈ pairs P, W (Second.origin P l.1 l.2) * coeff P f B ε l) ≤
      P.card * ((p:ℝ)+1) * (B * (1+(Δ:ℝ)) * (M + K * Real.sqrt 2)) := by
  let C := B * (1+(Δ:ℝ)) * (M + K * Real.sqrt 2)
  have he : (P.card:ℝ) * ((p:ℝ)+1) * C = ∑ _i ∈ P, ∑ _r ∈ tags 0 p, C := by
    simp [tags,mul_assoc]
  rw [he,sum_pairs]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_bands hx hs i 0 p]
  exact sum_le_sum fun r _ => weighted_band hx hs hB hb ha hi hp hf hf' ho W hn hM ht hk hl r

end
end BLBC.Sweep.Local.Manuscript
