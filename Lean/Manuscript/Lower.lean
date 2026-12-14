import Manuscript.RankTests

/-! §5.3. Freeze the partner rank in each rank interval. At fixed mesh the
weighted error is O(1/n). Finally let the mesh tend to zero. -/
namespace BLBC.Sweep.Manuscript.First
open Classical Finset MeasureTheory Filter Topology BoundedContinuousFunction
open scoped NNReal
noncomputable section
set_option maxHeartbeats 850000

variable {P : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {B t Δ L m : ℕ} {K : ℝ≥0}

lemma rank_interval (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P Del)
    (hi : i ∈ P) (hm : 0 < m) (r : ℕ)
    (g : PairMark → ℝ) (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, g x ≤ 1) (hl : LipschitzWith K g) :
    (∑ j ∈ rankGroup P m i r, g (pairMark P (i,j))) ≤
      B * (∑ j ∈ rankGroup P m i r, if ¬ Visible P i j then g (pairMark P (i,j)) else 0)
      + (∑ _ ∈ rankGroup P m i r, 2 * (K:ℝ) / m) +
      B * (1 + (Δ:ℝ)) * (1 + (K:ℝ) * Real.sqrt 2) := by
  let Q := rankGroup P m i r
  rcases Q.eq_empty_or_nonempty with he|⟨z,hz⟩
  · unfold Q at he
    rw [he]; simp; positivity
  let ψ (p : Pt) := max 0 (g (p,R P i,R P z) - K/m)
  have hψ : LipschitzWith K ψ := by
    have hp : LipschitzWith K (fun p : Pt => g (p,R P i,R P z)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa [Prod.dist_eq (x := (x,R P i,R P z)),max_eq_left dist_nonneg] using
        hl.dist_le_mul (x,R P i,R P z) (y,R P i,R P z)
    have h' : LipschitzWith K (fun p : Pt => g (p,R P i,R P z) - K/m) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_sub_right]
      exact hp.dist_le_mul x y
    exact h'.const_max 0
  have ht (p) : ψ p ≤ 1 :=
    max_le zero_le_one (le_trans (sub_le_self _ (by positivity)) (hg' _))
  have h := weighted hB hb ha hi (rank_closed P m i r)
    (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2) (step P (R P))
    (step_norm (fun _ h => ⟨(R_pos h).le,R_le h⟩)) ψ (fun _ => le_max_left _ _)
    ht K.coe_nonneg hψ.dist_le_mul
  let F (j) := ψ (base P i j)
  have h' : (∑ j ∈ Q, F j) ≤ B * (∑ j ∈ Q, if ¬ Visible P i j then F j else 0) +
      B * (1 + (Δ:ℝ)) * (1 + (K:ℝ) * Real.sqrt 2) := by
    simpa only [F,Q,base_under,mark_eq,massPoint] using h
  have e (j) (hj : j ∈ Q) :
      F j ≤ g (pairMark P (i,j)) ∧ g (pairMark P (i,j)) ≤ F j + 2*(K:ℝ)/m := by
    obtain ⟨hj',he⟩ := mem_filter.mp hj
    obtain ⟨hz',he'⟩ := mem_filter.mp hz
    have hr := bin_close hm (R_pos (mem_filter.mp hj').1).le
      (R_pos (mem_filter.mp hz').1).le (he.trans he'.symm)
    have hd : dist (pairMark P (i,j)) (base P i j,R P i,R P z) ≤ 1/(m:ℝ) := by
      simp only [pairMark,Prod.dist_eq,dist_self,Real.dist_eq,max_le_iff]
      exact ⟨by positivity,by positivity,hr.le⟩
    have hdist := (hl.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg)
    rw [Real.dist_eq,abs_le,mul_one_div] at hdist
    unfold F ψ
    refine ⟨max_le (hg _) (by linarith),?_⟩
    rw [mul_div_assoc]
    linarith [le_max_right 0 (g (base P i j,R P i,R P z) - (K:ℝ)/m)]
  have hle : (∑ j ∈ Q, g (pairMark P (i,j))) ≤
      (∑ j ∈ Q, F j) + (∑ _ ∈ Q, 2*(K:ℝ)/m) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun j hj => (e j hj).2
  have hhid : (∑ j ∈ Q, if ¬ Visible P i j then F j else 0) ≤
      ∑ j ∈ Q, if ¬ Visible P i j then g (pairMark P (i,j)) else 0 := by
    apply sum_le_sum
    intro j hj
    split
    · exact (e j hj).1
    · exact le_rfl
  change (∑ j ∈ Q, _) ≤ (B:ℝ) * (∑ j ∈ Q, _) + (∑ _ ∈ Q, _) + _
  linarith only [hle,h',mul_le_mul_of_nonneg_left hhid (Nat.cast_nonneg B)]

lemma weighted_anchor (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P Del)
    (hi : i ∈ P) (hm : 0 < m)
    (g : PairMark → ℝ) (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, g x ≤ 1) (hl : LipschitzWith K g) :
    (∑ j ∈ Sweep.partners P i, g (pairMark P (i,j))) ≤
      B * (∑ j ∈ Sweep.partners P i, if ¬ Visible P i j then g (pairMark P (i,j)) else 0)
      + P.card * (2 * (K:ℝ) / m) +
      (range (m+1)).card * (B * (1 + (Δ:ℝ)) * (1 + (K:ℝ) * Real.sqrt 2)) := by
  have h := sum_le_sum (s := range (m+1)) fun r _ => rank_interval hB hb ha hi hm r g hg hg' hl
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_groups,sum_groups,sum_groups,
    sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at h
  refine h.trans (add_le_add_left (add_le_add_right ?_ _) _)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity)

theorem finite_lower (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P Del)
    (hn : 0 < P.card) (hm : 0 < m)
    (g : PairMark → ℝ) (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, g x ≤ 1) (hl : LipschitzWith K g) :
    (∫ x, g x ∂(M P)) ≤ B * (∫ x, g x ∂(H P)) + 2*(K:ℝ)/m +
      (range (m+1)).card * (B * (1 + (Δ:ℝ)) * (1 + (K:ℝ) * Real.sqrt 2)) / P.card := by
  have h := sum_le_sum (s := P) fun i hi => weighted_anchor hB hb ha hi hm g hg hg' hl
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at h
  rw [M,H,sample_integral,sample_integral,hidden,sum_filter,sum_pairs,sum_pairs]
  have hpos : 0 < (P.card:ℝ) := by positivity
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
  refine h.trans (le_of_eq ?_)
  field_simp

theorem lemma_5_2 (hB : ThmBound L t Δ B) (hb : 0 < B)
    {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    {μ η : FiniteMeasure PairMark}
    (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 μ))
    (hη : Tendsto (fun n => H (A n)) atTop (𝓝 η)) :
    (μ : Measure PairMark) ≤ (B:ℝ≥0) • (η : Measure PairMark) := by
  apply lipschitz_tests
  intro g K hl hg hg'
  rw [scaled_integral]
  have h₁ := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ g
  have h₂ := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hη g
  have hlim : Tendsto (fun m : ℕ => 2*(K:ℝ)/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  let b := (B:ℝ) * ∫ x, g x ∂(η : Measure PairMark)
  have hf := hlim.const_add b
  rw [add_zero] at hf
  apply ge_of_tendsto hf
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  let C : ℝ := (range (m+1)).card * (B * (1 + (Δ:ℝ)) * (1 + (K:ℝ) * Real.sqrt 2))
  have hz : Tendsto (fun n => C / (A n).card) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have h₃ := (((h₂.const_mul (B:ℝ)).add_const (2*(K:ℝ)/m)).add hz)
  rw [add_zero] at h₃
  refine le_of_tendsto_of_tendsto h₁ h₃ ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n hn'
  exact finite_lower hB hb (ha n) hn' hm g hg hg' hl

end
end BLBC.Sweep.Manuscript.First
