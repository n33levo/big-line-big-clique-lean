import BLBC.Section4.Localize

/-!
# Hidden-pair lower bound (Lemma 4.1)

We test the four coordinates simultaneously. For an oscillation at most ε
on cells of diameter 1/m, the loss after normalization is bounded by
ε + (m+1)² B (Δ+1) / n. We send n to infinity first.
-/
namespace BLBC.Sweep
open Classical Finset MeasureTheory Filter Topology BoundedContinuousFunction
open scoped NNReal
noncomputable section

variable {P Q : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {B t Δ L m : ℕ} {ε : ℝ}

lemma anchor_test (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P Del)
    (hi : i ∈ P) (hQ : BlockerClosed P Q) (ho : i ∉ Q)
    (f : Pt → ℝ) (hf : ∀ j, 0 ≤ f j) (hf' : ∀ j, f j ≤ 1)
    (hosc : ∀ j ∈ Q, ∀ k ∈ Q, f j ≤ f k + ε) :
    (∑ j ∈ Q, f j) ≤ B * (∑ j ∈ Q, if ¬ Visible P i j then f j else 0)
      + Q.card * ε + B * ((Δ:ℝ) + 1) := by
  rcases Q.eq_empty_or_nonempty with rfl|hne
  · simp; positivity
  obtain ⟨k,hk,hmin⟩ := Q.exists_min_image f hne
  obtain ⟨S,hs,hh,hc⟩ := anchor hB ha.1 ha.2.1 ha.2.2 hi hQ ho
  have hcard : (Q.card:ℝ) ≤ B * ((S.card:ℝ) + Δ + 1) := by
    have h₁ := Nat.mod_lt Q.card hb
    have h₂ := Nat.div_add_mod Q.card B
    have h₃ := Nat.mul_le_mul_left B hc
    exact_mod_cast (show Q.card ≤ B * (S.card + Δ + 1) by rw [Nat.mul_add, Nat.mul_one]; omega)
  have hsum : S.card * f k ≤ ∑ j ∈ Q, if ¬ Visible P i j then f j else 0 := by
    rw [← sum_filter]
    calc
      _ = ∑ _ ∈ S, f k := by simp
      _ ≤ ∑ j ∈ S, f j := sum_le_sum (fun j hj => hmin j (hs hj))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_filter.mpr ⟨hs hj,hh j hj⟩) (fun j _ _ => hf j)
  calc
    _ ≤ ∑ _ ∈ Q, (f k + ε) := sum_le_sum fun j hj => hosc j hj k hk
    _ = Q.card*f k + Q.card*ε := by rw [sum_const,nsmul_eq_mul,mul_add]
    _ ≤ B * ((S.card:ℝ) + Δ + 1)*f k + Q.card*ε := by gcongr; exact hf _
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg B)
      have h₂ := mul_le_mul_of_nonneg_left (hf' k) (show 0 ≤ B * ((Δ:ℝ) + 1) by positivity)
      linarith

def grid (m : ℕ) := range (m+1) ×ˢ range (m+1)

lemma sum_groups (P : Finset Pt) (m : ℕ) (i : Pt) (f : Pt → ℝ) :
    (∑ r ∈ grid m, ∑ j ∈ groupAt P m i r, f j) = ∑ j ∈ partners P i, f j := by
  apply sum_fiberwise_of_maps_to (g := cell P m i) _ f
  intro j hj
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bin_le _ (progress_bounds _ _ _).2)),
    mem_range.mpr (Nat.lt_succ_of_le (bin_le _ (R_le (mem_filter.mp hj).1)))⟩

lemma sum_pairs (P : Finset Pt) (f : Pt × Pt → ℝ) :
    (∑ p ∈ pairs P, f p) = ∑ i ∈ P, ∑ j ∈ partners P i, f (i,j) := by
  simp only [pairs,partners,sum_filter,sum_product]

lemma anchor_cells (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P Del)
    (hi : i ∈ P) (hm : 0 < m) (hε : 0 ≤ ε)
    (g : PairMark → ℝ) (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, g x ≤ 1)
    (hosc : ∀ x ∈ pairCube, ∀ y ∈ pairCube, dist x y < 1 / (m:ℝ) → dist (g x) (g y) < ε) :
    (∑ j ∈ partners P i, g (pairMark P (i,j))) ≤
      B * (∑ j ∈ partners P i, if ¬ Visible P i j then g (pairMark P (i,j)) else 0)
      + P.card * ε + (grid m).card * (B * ((Δ:ℝ)+1)) := by
  let f := fun j => g (pairMark P (i,j))
  let f' := fun j => if ¬ Visible P i j then f j else 0
  have hcell (r : ℕ × ℕ) :
      (∑ j ∈ groupAt P m i r, f j) ≤ B * (∑ j ∈ groupAt P m i r, f' j)
        + (∑ _ ∈ groupAt P m i r, ε) + B * ((Δ:ℝ)+1) := by
    rw [sum_const,nsmul_eq_mul]
    have hnot : i ∉ groupAt P m i r := by simp [groupAt,partners]
    refine anchor_test hB hb ha hi (group_closed _ _ _ _) hnot f
      (fun _ => hg _) (fun _ => hg' _) ?_
    intro j hj k hk
    obtain ⟨hj,ej⟩ := mem_filter.mp hj
    obtain ⟨hk,ek⟩ := mem_filter.mp hk
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    obtain ⟨hk,hy⟩ := mem_filter.mp hk
    have hd := hosc _ (pair_mem (mem_pairs.mpr ⟨hi,hj,hx⟩))
      _ (pair_mem (mem_pairs.mpr ⟨hi,hk,hy⟩)) (cell_dist hm hj hk (ej.trans ek.symm))
    rw [Real.dist_eq,abs_lt] at hd
    unfold f
    linarith
  have h := sum_le_sum (s := grid m) (fun r _ => hcell r)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_groups,sum_groups,sum_groups,
    sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at h
  refine h.trans (add_le_add_left (add_le_add_right ?_ _) _)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hε

theorem finite_lower (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P Del)
    (hn : 0 < P.card) (hm : 0 < m) (hε : 0 ≤ ε)
    (g : PairMark → ℝ) (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, g x ≤ 1)
    (hosc : ∀ x ∈ pairCube, ∀ y ∈ pairCube, dist x y < 1 / (m:ℝ) → dist (g x) (g y) < ε) :
    (∫ x, g x ∂(M P)) ≤ B * (∫ x, g x ∂(H P)) + ε +
      (grid m).card * (B * ((Δ:ℝ)+1)) / P.card := by
  have h := sum_le_sum (s := P) fun i hi => anchor_cells hB hb ha hi hm hε g hg hg' hosc
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at h
  rw [M,H,sample_integral,sample_integral,hidden,sum_filter,sum_pairs,sum_pairs]
  have hpos : 0 < (P.card:ℝ) := by positivity
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
  refine h.trans (le_of_eq ?_)
  field_simp


/-- **Lemma 4.1** in the equivalent multiplication form M ≤ B H.
The limits are arbitrary simultaneous weak limits of the actual measures. -/
theorem lemma_4_1 (hB : ThmBound L t Δ B) (hb : 0 < B)
    {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    {μ η : FiniteMeasure PairMark}
    (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 μ))
    (hη : Tendsto (fun n => H (A n)) atTop (𝓝 η)) :
    (μ : Measure PairMark) ≤ (B:ℝ≥0) • (η : Measure PairMark) := by
  apply measure_le_tests
  intro g hg hg'
  rw [scaled_integral]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hu := (show IsCompact pairCube from isCompact_Icc).uniformContinuousOn_of_continuous
    g.continuous.continuousOn
  obtain ⟨δ,hδ,hgδ⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  obtain ⟨m,hm,hm'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ))).exists
  have hosc : ∀ x ∈ pairCube, ∀ y ∈ pairCube, dist x y < 1 / (m:ℝ) → dist (g x) (g y) < ε :=
    fun x hx y hy hxy => hgδ x hx y hy (hxy.trans hm')
  let C : ℝ := (grid m).card * (B * ((Δ:ℝ)+1))
  have hz : Tendsto (fun n => C / (A n).card) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have h₁ := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ g
  have h₂ := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hη g
  have h₃ := (((h₂.const_mul (B:ℝ)).add_const ε).add hz)
  rw [add_zero] at h₃
  refine le_of_tendsto_of_tendsto h₁ h₃ ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n hn'
  exact finite_lower hB hb (ha n) hn' hm hε.le g hg hg' hosc

end
end BLBC.Sweep
