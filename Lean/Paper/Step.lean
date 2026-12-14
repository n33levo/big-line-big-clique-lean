import Paper.Rectangles

/-! Approximation of tests by step functions in the two ranks (or
abscissas). The spatial test can still vary with the rectangle. -/
namespace BLBC.Sweep.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 3000
variable {p : ℕ} {r : ℕ × ℕ}

variable {E : Type} [MeasurableSpace E] {σ τ : Measure E}
  [IsFiniteMeasure σ] [IsFiniteMeasure τ] {u : E → Pt} {G : Pt → E → ℝ}

lemma by_cells (hu : Measurable u) (hs : ∀ᵐ x ∂σ, u x ∈ square)
    (hm : ∀ z, Measurable (G z)) (hb : ∀ z x, G z x ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ x, Continuous (fun z => G z x)) :
    Tendsto (fun p => ∑ r ∈ cells p, ∫ x in u ⁻¹' rect p r, G (corner p r) x ∂σ)
      atTop (𝓝 (∫ x, G (u x) x ∂σ)) := by
  let T (p : ℕ) (r : ℕ × ℕ) := (u ⁻¹' rect p r).indicator (G (corner p r))
  let F (p : ℕ) (x : E) := ∑ r ∈ cells p, T p r x
  have hi (z) : Integrable (G z) σ :=
    (integrable_const (μ := σ) (1:ℝ)).mono' (hm z).aestronglyMeasurable (.of_forall fun x =>
      (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (hb z x).1).trans_le (hb z x).2))
  have ht (p r) : Integrable (T p r) σ := (hi _).indicator (hu (rect_meas p r))
  have hf (p) : Integrable (F p) σ := integrable_finsetSum _ (fun r _ => ht p r)
  have he (p) (x : E) (hx : u x ∈ square) :
      F p x = G (corner p (label p (u x))) x := by
    unfold F
    rw [Finset.sum_eq_single_of_mem _ (label_mem hx p)]
    · exact Set.indicator_of_mem (show x ∈ u ⁻¹' rect p (label p (u x)) from rfl) _
    · intro r _ h
      exact Set.indicator_of_notMem (show x ∉ u ⁻¹' rect p r from fun h' => h (Eq.symm h')) _
  have ht' : Tendsto (fun p => ∫ x, F p x ∂σ) atTop (𝓝 (∫ x, G (u x) x ∂σ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun p => (hf p).aestronglyMeasurable) (integrable_const _) ?_ ?_
    swap
    · filter_upwards [hs] with x hx
      simp_rw [fun p => he p x hx]
      exact ((hc x).tendsto _).comp (corner_tendsto hx)
    · intro p
      filter_upwards [hs] with x hx
      rw [he p x hx,Real.norm_eq_abs,abs_of_nonneg (hb _ _).1]
      exact (hb _ _).2
  apply ht'.congr'
  filter_upwards with p
  unfold F
  rw [integral_finsetSum _ (fun r _ => ht p r)]
  exact sum_congr rfl fun r _ => integral_indicator (hu (rect_meas _ _))

lemma compare_cells (hu : Measurable u) (hs : ∀ᵐ x ∂σ, u x ∈ square)
    (ht : ∀ᵐ x ∂τ, u x ∈ square)
    (hm : ∀ z, Measurable (G z)) (hb : ∀ z x, G z x ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ x, Continuous (fun z => G z x)) (B : ℕ)
    (h : ∀ p : ℕ, 0 < p → ∀ r ∈ cells p,
      (∫ x in u ⁻¹' rect p r, G (corner p r) x ∂σ) ≤
        B * ∫ x in u ⁻¹' rect p r, G (corner p r) x ∂τ) :
    (∫ x, G (u x) x ∂σ) ≤ B * ∫ x, G (u x) x ∂τ := by
  refine le_of_tendsto_of_tendsto (by_cells hu hs hm hb hc)
    ((by_cells hu ht hm hb hc).const_mul (B:ℝ)) ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  rw [Finset.mul_sum]
  exact sum_le_sum (h p hp)

end
end BLBC.Sweep.Paper
