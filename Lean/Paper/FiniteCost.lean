import Paper.UnitMass

/-! Page 22. Bound the positive part of the normalized finite sum itself. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset BLBC.Sweep.Local.Manuscript
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1500000
variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}
  {P J : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {r : ℕ × ℕ}
open BLBC.Sweep.Manuscript.First
open BLBC.Sweep.Paper
open BLBC.Sweep.Paper renaming rect → rankBox
variable {S : Set Pt} {ω : Process} {φ : ℕ → ℕ}

lemma sample_exact (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ x ∈ P, x ∈ square)
    (hr : 0 < R) (B p : ℕ) (r : ℕ × ℕ) (Del : SimpleGraph Pt) (v : Pt → Pt) (q : Pt) :
    statistic (rankBox p r) B R (raw P Del v q) =
      (mass * B)⁻¹ * ((∑ i ∈ P, deficit P (bucket P i p r) i B R q) / (R:ℝ)^2) := by
  rw [finite_statistic hs hr,sum_pairs,← mul_div_assoc,mul_sum]
  apply congrArg (· / (R:ℝ)^2)
  refine sum_congr rfl fun i hi => ?_
  unfold deficit
  dsimp only
  rw [bucket,sum_filter,sum_filter,mul_sum,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := (mem_filter.mp hj).1
  have hl : (i,j) ∈ pairs P := mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj'⟩,(mem_filter.mp hj).2⟩
  have he : xy (abscissas (i,j)) = (X P i,X P j) := by
    simp [xy,abscissas,unitCoord,X_true hx,clip_eq (hs i hi).1,clip_eq (hs j hj').1]
  let W := Manuscript.weight P.card R (Second.origin P i j) q
  have hh : flags (physical P Del v q (i,j)).2 = true ↔ ¬ Visible P i j := by
    simp [flags,physical,hidden,hl]
  rw [markedWeight,ψ,exactTest,ind]
  change W / mass * ((B:ℝ)⁻¹ * ((rankBox p r).indicator _ (xy (abscissas (i,j))) -
    B * (if flags (physical P Del v q (i,j)).2 then
      (rankBox p r).indicator _ (xy (abscissas (i,j))) else 0))) = _
  rw [he,if_congr hh rfl rfl]
  by_cases h : (X P i,X P j) ∈ rankBox p r <;> by_cases h' : Visible P i j <;>
    simp [h,h',W,div_eq_mul_inv] <;> ring

theorem finite_cost (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ x ∈ P, x ∈ square)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P Del)
    (hn : 0 < P.card) (hr : 0 < R) (v : Pt → Pt) (p : ℕ) (r : ℕ × ℕ) :
    value (law m P Del v : Measure Process) (fun ω => max (statistic (rankBox p r) B R ω) 0) ≤
      ENNReal.ofReal ((mass * B)⁻¹ * (Manuscript.factor Q 0 B Δ *
        (1/(P.card:ℝ) + 2 * Real.sqrt 2 / R))) := by
  rw [law_map,value,lintegral_map ((statistic_meas (rect_meas _ _) _ _).max
    measurable_const).ennreal_ofReal (raw_meas _ _ _)]
  have hi := (err_int m P p r B R).div_const ((R:ℝ)^2)
  have h₀ : 0 ≤ (mass * (B:ℝ))⁻¹ := inv_nonneg.mpr (mul_nonneg mass_pos.le (Nat.cast_nonneg B))
  have hh : ∀ᵐ q ∂(m : Measure Pt), 0 ≤ (mass * B)⁻¹ * (err P p r B R q / (R:ℝ)^2) :=
    .of_forall fun _ => mul_nonneg h₀
      (div_nonneg (sum_nonneg fun _ _ => le_max_right _ _) (sq_nonneg _))
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (err_bound hm hv hs hB hb ha hn hr p r) h₀))
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) hh]
  apply lintegral_mono
  intro q
  apply ENNReal.ofReal_le_ofReal
  rw [sample_exact hx hs hr]
  refine max_le (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) h₀)
    (mul_nonneg h₀ (div_nonneg (sum_nonneg fun _ _ => le_max_right _ _) (sq_nonneg _)))
  exact sum_le_sum fun _ _ => le_max_left _ _

end
end BLBC.Sweep.Local.Paper
