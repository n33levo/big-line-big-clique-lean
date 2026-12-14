import Manuscript.TestWeight
/-! Average the spatial weights over any measurable event E of centres.
Taking E to be the positive-deficit event gives the positive-part estimate.
This is summation by parts integrated over E. -/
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

variable {E : Set Pt}

def meanWeight (m : ProbabilityMeasure Pt) (E : Set Pt) (n R : ℕ) (x : Pt) :=
  ∫ q in E, weight n R x q ∂(m : Measure Pt)

lemma cost_nn (Q : Set Pt) (n R : ℕ) : 0 ≤ cost Q n R := by unfold cost; positivity
lemma slope_nn (Q : Set Pt) (n R : ℕ) : 0 ≤ slopeCost Q n R := by
  have := cost_nn Q n R
  unfold slopeCost
  positivity

lemma mean_nn (m : ProbabilityMeasure Pt) (E : Set Pt) (n R : ℕ) (x) : 0 ≤ meanWeight m E n R x :=
  integral_nonneg fun _ => tent_nn _

lemma supported_bound {u : Pt → ℝ} {S : Set Pt} {C : ℝ}
    (hi : Integrable u (m : Measure Pt)) (hs : MeasurableSet S)
    (hs' : ∀ x, u x ≠ 0 → x ∈ S) (hc : ∀ x, ‖u x‖ ≤ C) (hc' : 0 ≤ C) :
    ‖∫ q in E, u q ∂(m : Measure Pt)‖ ≤ (m : Measure Pt).real S * C := by
  have hi' : Integrable (S.indicator (fun _ : Pt => C)) (m : Measure Pt) :=
    (integrable_const _).indicator hs
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm.restrict hi'.restrict
    (fun x => ?_)).trans ((setIntegral_le_integral hi' (.of_forall fun x =>
      Set.indicator_nonneg (fun _ _ => hc') _)).trans_eq ?_))
  · by_cases h : u x = 0
    · rw [h,norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hc') _
    rw [Set.indicator_of_mem (hs' x h)]
    exact hc _
  · rw [integral_indicator hs,setIntegral_const,smul_eq_mul]

lemma mean_bound (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (E : Set Pt) (hn : 0 < n) (hr : 0 < R) (x : Pt) : meanWeight m E n R x ≤ cost Q n R := by
  have h := supported_bound (E := E) (weight_integrable m n R x) (reaches_meas n R x)
    (fun q => reaches_of_ne hr) (C := 1) (fun q => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ weight n R x q from tent_nn _)]
      exact tent_le _) zero_le_one
  rw [mul_one] at h
  exact (le_abs_self _).trans (h.trans (reaches_bound hm hv hn R x))

lemma mean_lip (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (E : Set Pt) (hn : 0 < n) (hr : 0 < R) (x y : Pt) :
    dist (meanWeight m E n R x) (meanWeight m E n R y) ≤ slopeCost Q n R * dist x y := by
  have hi := weight_integrable m n R
  rw [dist_eq_norm,meanWeight,meanWeight,← integral_sub (hi x).restrict (hi y).restrict]
  have h : ∀ q, (weight n R x - weight n R y) q ≠ 0 → q ∈ reaches n R x ∪ reaches n R y := by
    intro q h
    by_cases h' : weight n R x q = 0
    · exact Or.inr (reaches_of_ne hr (fun h'' => h (by simp [h',h''])))
    exact Or.inl (reaches_of_ne hr h')
  refine (supported_bound (E := E) ((hi x).sub (hi y))
    ((reaches_meas _ _ _).union (reaches_meas _ _ _)) h
    (C := (R:ℝ)⁻¹ * n * dist x y)
    (fun q => by simpa only [Pi.sub_apply,← dist_eq_norm] using weight_lip n R x y q)
    (by positivity)).trans ?_
  rw [slopeCost,mul_assoc (2 * cost Q n R)]
  exact mul_le_mul_of_nonneg_right ((measureReal_union_le _ _).trans
    ((add_le_add (reaches_bound hm hv hn R x) (reaches_bound hm hv hn R y)).trans_eq
      (two_mul _).symm)) (by positivity : 0 ≤ (R:ℝ)⁻¹ * n * dist x y)

end
end BLBC.Sweep.Local.Manuscript
