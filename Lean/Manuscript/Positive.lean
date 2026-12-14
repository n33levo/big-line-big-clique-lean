import Manuscript.MeanWeight
import Manuscript.SpatialTest

/-! Positive part of the finite weighted deficit. The two reciprocal
terms come from the terminal weight and the variation respectively. -/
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

def factor (Q : Set Pt) (p B Δ : ℕ) :=
  ((p:ℝ)+1) * (B * (1+(Δ:ℝ))) * (volume Q).toReal⁻¹ * 4

lemma total_integrable (m : ProbabilityMeasure Pt) (P : Finset Pt) (R B : ℕ) (f : C(Ends,ℝ))
    (ε : ℝ) : Integrable (total P R B f ε) (m : Measure Pt) := by
  exact integrable_finsetSum _ fun l _ => (weight_integrable m P.card R _).mul_const _

lemma total_integral (m : ProbabilityMeasure Pt) (P : Finset Pt) (R B : ℕ) (f : C(Ends,ℝ))
    (ε : ℝ) (E : Set Pt) :
    (∫ q in E, total P R B f ε q ∂(m : Measure Pt)) =
      ∑ l ∈ pairs P, meanWeight m E P.card R (Second.origin P l.1 l.2) * coeff P f B ε l := by
  unfold total meanWeight
  rw [integral_finsetSum _ (fun l _ => ((weight_integrable m P.card R _).mul_const _).restrict)]
  exact sum_congr rfl fun _ _ => integral_mul_const _ _

lemma cost_simplify (Q : Set Pt) (p B Δ : ℕ) (hn : 0 < n) (hr : 0 < R) :
    n * ((p:ℝ)+1) * (B * (1+(Δ:ℝ)) * (cost Q n R + slopeCost Q n R * Real.sqrt 2)) /
      (R:ℝ)^2 = factor Q p B Δ * (1/(n:ℝ) + 2 * Real.sqrt 2 / R) := by
  unfold factor slopeCost cost
  have hr' : (R:ℝ) ≠ 0 := by positivity
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem positive_part (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ x ∈ P, x ∈ square)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P Del)
    (hp : 0 < p) (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ 1) (ho : oscillates f p ε)
    (hn : 0 < P.card) (hr : 0 < R) (v : Pt → Pt) :
    value (law m P Del v : Measure Process) (fun ω => max (deficitAt (diff f B ε) hr ω) 0) ≤
      ENNReal.ofReal (factor Q p B Δ * (1/(P.card:ℝ) + 2 * Real.sqrt 2 / R)) := by
  rw [law_map,value,lintegral_map ((deficit_measurable _ hr).max measurable_const).ennreal_ofReal
    (raw_meas _ _ _)]
  simp_rw [deficit_finite hs]
  let T := total P R B f ε
  let E := {q : Pt | 0 < T q}
  have ht : Continuous T := continuous_finsetSum _ fun l _ =>
    (tent_cont.comp ((continuous_const (y := (R:ℝ)⁻¹)).smul (zoom_cont P.card _))).mul
      continuous_const
  have he : MeasurableSet E := measurableSet_lt measurable_const ht.measurable
  have h (q : Pt) : max (T q / (R:ℝ)^2) 0 = E.indicator T q / (R:ℝ)^2 := by
    by_cases hq : q ∈ E
    · rw [Set.indicator_of_mem hq,max_eq_left (div_nonneg (le_of_lt hq) (sq_nonneg _))]
    · rw [Set.indicator_of_notMem hq,zero_div,
        max_eq_right (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hq) (sq_nonneg _))]
  have hi : Integrable (fun q => max (T q / (R:ℝ)^2) 0) (m : Measure Pt) :=
    by
      simp_rw [h]
      exact ((total_integrable m P R B f ε).indicator he).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => le_max_right _ _)]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [h]
  rw [integral_div,integral_indicator he,show T = total P R B f ε from rfl,total_integral,
    ← cost_simplify Q p B Δ hn hr]
  exact div_le_div_of_nonneg_right (weighted_pairs hx hs hB hb ha hp hf hf' ho
    (meanWeight m E P.card R) (mean_nn _ _ _ _) (cost_nn _ _ _)
    (mean_bound hm hv E hn hr) (slope_nn _ _ _) (mean_lip hm hv E hn hr)) (sq_nonneg _)

end
end BLBC.Sweep.Local.Manuscript
