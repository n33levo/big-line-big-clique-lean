import Paper.Step

/-! Page 9. Use the weighted prefix inequality on one rank interval
at each anchor. The test depends only on the spatial mark. -/
namespace BLBC.Sweep.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 3000
variable {p : ℕ} {r : ℕ × ℕ}

open Manuscript.First BoundedContinuousFunction
variable {B L t Δ : ℕ} {K : ℝ≥0} {P : Finset Pt} {D : SimpleGraph Pt}
  {A : ℕ → Finset Pt} {Del : ℕ → SimpleGraph Pt} {μ η : FiniteMeasure PairMark}

def ranksIn (p r) := ranks ⁻¹' rect p r
lemma ranksIn_meas (p r) : MeasurableSet (ranksIn p r) := measurable_snd (rect_meas _ _)

lemma rank_boundary (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 μ)) (hp : 0 < p) (r) :
    (μ : Measure PairMark) (frontier (ranksIn p r)) = 0 := by
  have h : ∀ᵐ z ∂(μ.map ranks : Measure Pt), z ∉ frontier (rect p r) := by
    rw [rank_marginal hn hμ,Measure.volume_eq_prod]
    exact ae_restrict_of_ae (avoids hp r)
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ae_of_ae_map (show Measurable ranks from measurable_snd).aemeasurable h]
    with z hz h'
  exact hz ((show Continuous ranks from continuous_snd).frontier_preimage_subset _ h')

lemma finite_rect (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P D)
    (hn : 0 < P.card) (p r) (ψ : Pt → ℝ)
    (hg : ∀ x, 0 ≤ ψ x) (hg' : ∀ x, ψ x ≤ 1) (hl : LipschitzWith K ψ) :
    (∫ x in ranksIn p r, ψ x.1 ∂(M P)) ≤ B * (∫ x in ranksIn p r, ψ x.1 ∂(H P)) +
      B * (1 + (Δ:ℝ)) * (1 + (K:ℝ) * Real.sqrt 2) / P.card := by
  let C := B * (1 + (Δ:ℝ)) * (1 + (K:ℝ) * Real.sqrt 2)
  let g := (ranksIn p r).indicator (fun z => ψ z.1)
  have hh (i) (hi : i ∈ P) :
      (∑ j ∈ partners P i, g (pairMark P (i,j))) ≤
        B * (∑ j ∈ partners P i, if ¬ Visible P i j then g (pairMark P (i,j)) else 0) + C := by
    by_cases he : bin p (R P i) = r.1
    · have h := Manuscript.weighted hB hb ha hi (rank_closed P p i r.2)
        (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2) (step P (R P))
        (step_norm (fun _ h => ⟨(R_pos h).le,R_le h⟩)) ψ hg hg' K.coe_nonneg hl.dist_le_mul
      have ht : (∑ j ∈ rankGroup P p i r.2, ψ (base P i j)) ≤ B *
          (∑ j ∈ rankGroup P p i r.2, if ¬ Visible P i j then ψ (base P i j) else 0) + C := by
        simpa only [base_under,mark_eq,massPoint,C] using h
      have e (j) : g (pairMark P (i,j)) =
          if bin p (R P j) = r.2 then ψ (base P i j) else 0 := by
        simp [g,ranksIn,rect,ranks,Set.indicator,label,pairMark,Prod.ext_iff,he]
      rw [rankGroup,sum_filter,sum_filter] at ht
      simp_rw [e]
      refine ht.trans (le_of_eq ?_)
      congr 2
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> rfl
    · have e (j) : g (pairMark P (i,j)) = 0 := by
        simp [g,ranksIn,rect,ranks,label,pairMark,Prod.ext_iff,he]
      have hc : 0 ≤ C := by unfold C; positivity
      simpa [e] using hc
  have h := sum_le_sum hh
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  rw [← integral_indicator (ranksIn_meas p r),← integral_indicator (ranksIn_meas p r),
    M,H,sample_integral,sample_integral,hidden,sum_filter,sum_pairs,sum_pairs]
  have hpos : 0 < (P.card:ℝ) := by positivity
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
  refine h.trans (le_of_eq ?_)
  unfold g C
  field_simp

lemma rank_rect_limit (hB : ThmBound L t Δ B) (hb : 0 < B)
    (ha : ∀ n, Admissible L t Δ (A n) (Del n))
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 μ))
    (hη : Tendsto (fun n => H (A n)) atTop (𝓝 η))
    (hle : (η : Measure PairMark) ≤ μ) (hp : 0 < p) (r) (ψ : Pt → ℝ)
    (hg : ∀ x, 0 ≤ ψ x) (hg' : ∀ x, ψ x ≤ 1) (hl : LipschitzWith K ψ) :
    (∫ x in ranksIn p r, ψ x.1 ∂(μ : Measure PairMark)) ≤
      B * ∫ x in ranksIn p r, ψ x.1 ∂(η : Measure PairMark) := by
  let g : PairMark →ᵇ ℝ := ⟨⟨fun z => ψ z.1,hl.continuous.comp continuous_fst⟩,
    ⟨1,fun x y => by
      change dist (ψ x.1) (ψ y.1) ≤ 1
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [hg x.1,hg' x.1,hg y.1,hg' y.1]⟩⟩
  have hz := rank_boundary hn hμ hp r
  have hm := ranksIn_meas p r
  have hu := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (Second.restrict_limit hμ hm hz) g
  have hv := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (Second.restrict_limit hη hm ((hle _).trans_eq hz |>.antisymm bot_le)) g
  let C := B * (1+(Δ:ℝ)) * (1 + (K:ℝ)*Real.sqrt 2)
  have herr : Tendsto (fun n => C / (A n).card) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hh := (hv.const_mul (B:ℝ)).add herr
  rw [add_zero] at hh
  refine le_of_tendsto_of_tendsto hu hh ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n h
  exact finite_rect hB hb (ha n) h p r ψ hg hg' hl

end
end BLBC.Sweep.Paper
