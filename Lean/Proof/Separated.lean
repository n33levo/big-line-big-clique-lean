import Paper.Step
import BLBC.Section8.LocalOrder

/-! Page 22. Only use products of strictly separated rational intervals.
They exhaust the strictly ordered pairs, even when the gap is arbitrarily
small. Both the pair measure and its blocked submeasure have that support. -/
namespace BLBC.Sweep.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset Local
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 3000

def separated (p : ℕ) := (cells p).filter fun r => r.1+1 < r.2

lemma separated_late {z : Pt} (hz : z ∈ square) (ho : z.1 < z.2) :
    ∀ᶠ p in atTop, label p z ∈ separated p := by
  have hc := corner_tendsto hz
  have h0 : Tendsto (fun p : ℕ => (1:ℝ)/p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := hc.fst_nhds.add h0
  rw [add_zero] at hu
  filter_upwards [hu.eventually_lt hc.snd_nhds ho, eventually_gt_atTop 0] with p h hp
  change ((label p z).1:ℝ)/p + 1/p < ((label p z).2:ℝ)/p at h
  rw [← add_div,div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)<p)] at h
  exact mem_filter.mpr ⟨label_mem hz p,by exact_mod_cast h⟩

lemma intervals_separated {p : ℕ} (hp : 0 < p) {r : ℕ × ℕ} (hr : r ∈ separated p)
    {x y : ℝ} (hy : 0 ≤ y) (hx' : bin p x = r.1) (hy' : bin p y = r.2) :
    x < ((r.1:ℝ)+1)/p ∧ ((r.1:ℝ)+1)/p < (r.2:ℝ)/p ∧ (r.2:ℝ)/p ≤ y := by
  have h : 0 < (p:ℝ) := by positivity
  refine ⟨?_,?_,?_⟩
  · rw [lt_div_iff₀ h,mul_comm,← hx']
    exact Nat.lt_floor_add_one _
  · rw [div_lt_div_iff_of_pos_right h]
    exact_mod_cast (mem_filter.mp hr).2
  · rw [div_le_iff₀ h,mul_comm,← hy']
    exact Nat.floor_le (by positivity)

variable {E : Type} [MeasurableSpace E] {σ τ : Measure E}
  [IsFiniteMeasure σ] [IsFiniteMeasure τ] {u : E → Pt} {G : Pt → E → ℝ}

lemma by_separated (hu : Measurable u) (hs : ∀ᵐ x ∂σ, u x ∈ square ∧ (u x).1 < (u x).2)
    (hm : ∀ z, Measurable (G z)) (hb : ∀ z x, G z x ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ x, Continuous (fun z => G z x)) :
    Tendsto (fun p => ∑ r ∈ separated p, ∫ x in u ⁻¹' rect p r, G (corner p r) x ∂σ)
      atTop (𝓝 (∫ x, G (u x) x ∂σ)) := by
  let T (p : ℕ) (r : ℕ × ℕ) := (u ⁻¹' rect p r).indicator (G (corner p r))
  let F (p : ℕ) (x : E) := ∑ r ∈ separated p, T p r x
  have hi (z) : Integrable (G z) σ :=
    (integrable_const (μ := σ) (1:ℝ)).mono' (hm z).aestronglyMeasurable (.of_forall fun x =>
      (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (hb z x).1).trans_le (hb z x).2))
  have ht (p r) : Integrable (T p r) σ := (hi _).indicator (hu (rect_meas p r))
  have hf (p) : Integrable (F p) σ := integrable_finsetSum _ (fun r _ => ht p r)
  have he (p) (x : E) (hx : label p (u x) ∈ separated p) :
      F p x = G (corner p (label p (u x))) x := by
    unfold F
    rw [Finset.sum_eq_single_of_mem _ hx]
    · exact Set.indicator_of_mem (show x ∈ u ⁻¹' rect p (label p (u x)) from rfl) _
    · intro r _ h
      exact Set.indicator_of_notMem (show x ∉ u ⁻¹' rect p r from fun h' => h (Eq.symm h')) _
  have ht' : Tendsto (fun p => ∫ x, F p x ∂σ) atTop (𝓝 (∫ x, G (u x) x ∂σ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun p => (hf p).aestronglyMeasurable) (integrable_const _) ?_ ?_
    swap
    · filter_upwards [hs] with x hx
      apply (((hc x).tendsto _).comp (corner_tendsto hx.1)).congr'
      exact (separated_late hx.1 hx.2).mono fun p hp => (he p x hp).symm
    · intro p
      filter_upwards [hs] with x hx
      by_cases h : label p (u x) ∈ separated p
      · rw [he p x h,Real.norm_eq_abs,abs_of_nonneg (hb _ _).1]
        exact (hb _ _).2
      · have e : F p x = 0 := by
          apply Finset.sum_eq_zero
          intro r hr
          exact Set.indicator_of_notMem (show x ∉ u ⁻¹' rect p r from
            fun h' => h ((show label p (u x) = r from h').symm ▸ hr)) _
        simp [e]
  apply ht'.congr'
  filter_upwards with p
  unfold F
  rw [integral_finsetSum _ (fun r _ => ht p r)]
  exact sum_congr rfl fun r _ => integral_indicator (hu (rect_meas _ _))

lemma compare_separated (hu : Measurable u) (hs : ∀ᵐ x ∂σ, u x ∈ square ∧ (u x).1 < (u x).2)
    (ht : ∀ᵐ x ∂τ, u x ∈ square ∧ (u x).1 < (u x).2)
    (hm : ∀ z, Measurable (G z)) (hb : ∀ z x, G z x ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ x, Continuous (fun z => G z x)) (B : ℕ)
    (h : ∀ p : ℕ, 0 < p → ∀ r ∈ separated p,
      (∫ x in u ⁻¹' rect p r, G (corner p r) x ∂σ) ≤
        B * ∫ x in u ⁻¹' rect p r, G (corner p r) x ∂τ) :
    (∫ x, G (u x) x ∂σ) ≤ B * ∫ x, G (u x) x ∂τ := by
  refine le_of_tendsto_of_tendsto (by_separated hu hs hm hb hc)
    ((by_separated hu ht hm hb hc).const_mul (B:ℝ)) ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  rw [Finset.mul_sum]
  exact sum_le_sum (h p hp)

end
end BLBC.Sweep.Paper
