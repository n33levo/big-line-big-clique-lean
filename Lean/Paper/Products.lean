import Paper.WeakStar

/-! Distributional and weak-star convergence for the Lipschitz prefixes.
The divergence test has one uniformly convergent and one weak-star
convergent factor, in each of the two terms. -/
namespace BLBC.Sweep.Jacobian.Paper
open MeasureTheory Filter Topology Set Metric Manuscript
open scoped NNReal ENNReal ContDiff
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 3200
variable {f g φ : Pt → ℝ} {C D K : ℝ≥0} {F G : ℕ → Pt → ℝ}
attribute [local instance] haar

lemma weighted_int (b : Bool) (hφ : LipschitzWith K φ) (hs : HasCompactSupport φ)
    (hf : Continuous f) : Integrable (fun x => f x * coord b φ x) := by
  obtain ⟨M,hM⟩ := IsCompact.exists_bound_of_continuousOn hs hf.continuousOn
  refine ((coord_int b hφ hs).norm.const_mul M).mono'
    (hf.measurable.mul (coord_meas b φ)).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [norm_mul]
  by_cases hx : x ∈ tsupport φ
  · exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)
  · simp [coord_off b hx]

lemma varying_weight (b : Bool) (hφ : LipschitzWith K φ) (hs : HasCompactSupport φ)
    (hF : ∀ n, Continuous (F n)) (hf : Continuous f)
    (h₁ : TendstoUniformlyOn F f atTop (tsupport φ))
    (hm : ∀ n, Measurable (G n)) (hG : ∀ n x, ‖G n x‖ ≤ D) :
    Tendsto (fun n => (∫ x, F n x * coord b φ x * G n x) -
      (∫ x, f x * coord b φ x * G n x)) atTop (𝓝 0) := by
  let B := (∫ x, ‖coord b φ x‖) * D
  have hB : 0 ≤ B := by unfold B; positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (B+1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h₁ δ hd] with n hn
  have hi := weighted_int b hφ hs (hF n)
  have hj := weighted_int b hφ hs hf
  rw [dist_zero_right, ← dist_eq_norm]
  apply (estimate hi hj (hm n) (hG n)).trans_lt
  have e : (∫ x, ‖F n x * coord b φ x - f x * coord b φ x‖) ≤
      δ * (∫ x, ‖coord b φ x‖) := by
    rw [← integral_const_mul]
    apply integral_mono (hi.sub hj).norm ((coord_int b hφ hs).norm.const_mul δ)
    intro x
    change ‖F n x * coord b φ x - f x * coord b φ x‖ ≤ _
    rw [← sub_mul,norm_mul]
    by_cases hx : x ∈ tsupport φ
    · rw [← dist_eq_norm,dist_comm]
      exact mul_le_mul_of_nonneg_right (hn x hx).le (norm_nonneg _)
    · simp [coord_off b hx]
  refine (mul_le_mul_of_nonneg_right e D.coe_nonneg).trans_lt ?_
  rw [mul_assoc]
  exact (mul_lt_mul_of_pos_left (lt_add_one B) hd).trans_eq
    (div_mul_cancel₀ _ (by positivity : B+1 ≠ 0))

theorem distributional (b : Bool) (hF : ∀ n, LipschitzWith C (F n)) (hf : LipschitzWith C f)
    (h₁ : ∀ S, IsCompact S → TendstoUniformlyOn F f atTop S)
    (hφ : LipschitzWith K φ) (hs : HasCompactSupport φ) :
    Tendsto (fun n => ∫ x, φ x * coord b (F n) x) atTop (𝓝 (∫ x, φ x * coord b f x)) := by
  simp only [ibp b hφ hs hf,fun n => ibp b hφ hs (hF n)]
  apply Tendsto.neg
  have h := varying_weight (D := 1) b hφ hs
    (fun n => (hF n).continuous) hf.continuous (h₁ _ hs)
    (G := fun _ _ => 1) (fun _ => measurable_const) (by simp)
  simpa only [mul_one,sub_add_cancel,zero_add] using h.add_const (∫ x, f x * coord b φ x)

theorem weak_star (b : Bool) (hF : ∀ n, LipschitzWith C (F n)) (hf : LipschitzWith C f)
    (h₁ : ∀ S, IsCompact S → TendstoUniformlyOn F f atTop S)
    {a : Pt → ℝ} (ha : Integrable a) :
    Tendsto (fun n => ∫ x, a x * coord b (F n) x) atTop (𝓝 (∫ x, a x * coord b f x)) := by
  refine extend (fun _ => coord_meas _ _) (coord_meas _ _) (fun n => coord_bd b (hF n))
    (coord_bd b hf) ?_ ha
  intro ψ hs hψ
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hψ (by simp)
  exact distributional b hF hf h₁ hL hs

theorem product (b c : Bool) (hφ : LipschitzWith K φ) (hs : HasCompactSupport φ)
    (hF : ∀ n, LipschitzWith C (F n)) (hG : ∀ n, LipschitzWith D (G n))
    (hf : LipschitzWith C f) (hg : LipschitzWith D g)
    (h₁ : ∀ S, IsCompact S → TendstoUniformlyOn F f atTop S)
    (h₂ : ∀ S, IsCompact S → TendstoUniformlyOn G g atTop S) :
    Tendsto (fun n => ∫ x, F n x * coord b φ x * coord c (G n) x) atTop
      (𝓝 (∫ x, f x * coord b φ x * coord c g x)) := by
  have h := (varying_weight b hφ hs (fun n => (hF n).continuous) hf.continuous (h₁ _ hs)
    (fun n => coord_meas c (G n)) (fun n => coord_bd c (hG n))).add
      (weak_star c hG hg h₂ (weighted_int b hφ hs hf.continuous))
  simpa only [sub_add_cancel,zero_add] using h

lemma expanded (hφ : LipschitzWith K φ) (hs : HasCompactSupport φ)
    (hf : LipschitzWith C f) (hg : LipschitzWith D g) :
    pairing φ f g = -((∫ x, f x * coord true φ x * coord false g x) -
      (∫ x, f x * coord false φ x * coord true g x)) := by
  have hi (b c : Bool) := (weighted_int b hφ hs hf.continuous).mul_bdd
    (coord_meas c g).aestronglyMeasurable (.of_forall (coord_bd c hg))
  rw [lipschitz_divergence hφ hs hf hg,← integral_sub (hi _ _) (hi _ _)]
  simp only [pairing,det2,coord,Bool.false_eq_true,↓reduceIte,mul_sub,mul_assoc]

theorem weak {F G : ℕ → Pt → ℝ} (hφ : LipschitzWith K φ) (hs : HasCompactSupport φ)
    (hF : ∀ n, LipschitzWith C (F n)) (hG : ∀ n, LipschitzWith D (G n))
    (hf : LipschitzWith C f) (hg : LipschitzWith D g)
    (h₁ : ∀ S, IsCompact S → TendstoUniformlyOn F f atTop S)
    (h₂ : ∀ S, IsCompact S → TendstoUniformlyOn G g atTop S) :
    Tendsto (fun n => ∫ x, φ x * det2 (partials (F n) x) (partials (G n) x)) atTop
      (𝓝 (∫ x, φ x * det2 (partials f x) (partials g x))) := by
  change Tendsto (fun n => pairing φ (F n) (G n)) _ (𝓝 (pairing φ f g))
  simp only [expanded hφ hs hf hg,fun n => expanded hφ hs (hF n) (hG n)]
  exact ((product true false hφ hs hF hG hf hg h₁ h₂).sub
    (product false true hφ hs hF hG hf hg h₁ h₂)).neg

end
end BLBC.Sweep.Jacobian.Paper
