import BLBC.Section7.Varying

/-!
# Convergence of moving strict prefixes
-/
namespace BLBC.Sweep.Second
open MeasureTheory Filter Topology Set Finset BoundedContinuousFunction
noncomputable section

def under (p : Pt) := {z : Pt | z.2 < line p z.1}
def summand (p : Pt) (f : ℝ →ᵇ ℝ) (z : Pt) := if z.2 < line p z.1 then f z.1 else 0
def prefixSum (P : Finset Pt) (p : Pt) (f : ℝ →ᵇ ℝ) :=
  (∑ z ∈ P, summand p f z) / P.card
def vertex (P : Finset Pt) (p : Pt) := (prefixSum P p (const ℝ 1),prefixSum P p clip)

lemma empirical_integral {E : Type} [MeasurableSpace E] [Nonempty E] [MeasurableSingletonClass E]
    {P : Finset Pt} (hn : 0 < P.card) (f : Pt → E) (g : E → ℝ) :
    (∫ z, g z ∂(empirical P f : Measure E)) = (∑ i ∈ P, g (f i)) / P.card := by
  have hs := card_pos.mp hn
  simp only [empirical,hs,↓reduceDIte,ProbabilityMeasure.coe_mk,integral_smul_measure,
    integral_finsetSum_measure (s := P) (μ := fun i => Measure.dirac (f i))
      (f := g) (fun i _ => integrable_dirac (by simp)),integral_dirac,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,smul_eq_mul,div_eq_inv_mul]

lemma summand_meas (p : Pt) (f : ℝ →ᵇ ℝ) : Measurable (summand p f) :=
  Measurable.ite (measurableSet_lt measurable_snd ((line_cont p).measurable.comp measurable_fst))
    (f.continuous.measurable.comp measurable_fst) measurable_const

lemma off_line (ξ : Measure ℝ) (p : Pt) :
    ∀ᵐ z ∂ξ.prod unitVolume, z.2 ≠ line p z.1 := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun measurable_snd ((line_cont p).measurable.comp measurable_fst)).compl).mpr
  filter_upwards with x
  unfold unitVolume
  exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (line p x)))

lemma moving_summand {p z : Pt} {u : ℕ → Pt} (ht : Tendsto u atTop (𝓝 p))
    (hz : z.2 ≠ line p z.1) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun b : ℕ × Pt => summand (u b.1) f b.2) (atTop ×ˢ 𝓝 z) (𝓝 (summand p f z)) := by
  have hx : Tendsto (fun b : ℕ × Pt => b.2) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  have hu := ht.comp (tendsto_fst (f := atTop) (g := 𝓝 z))
  have hl : Tendsto (fun b : ℕ × Pt => line (u b.1) b.2.1) (atTop ×ˢ 𝓝 z) (𝓝 (line p z.1)) :=
    hu.fst_nhds.add (hu.snd_nhds.mul hx.fst_nhds)
  rcases lt_or_gt_of_ne hz with h|h
  · rw [summand,ite_eq_left h]
    refine ((f.continuous.tendsto _).comp hx.fst_nhds).congr' ?_
    filter_upwards [hx.snd_nhds.eventually_lt hl h] with b hb
    exact (ite_eq_left hb).symm
  · rw [summand,ite_eq_right h.not_gt]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl.eventually_lt hx.snd_nhds h] with b hb
    exact (ite_eq_right hb.not_gt).symm

lemma height_integral (p : Pt) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    (∫ y, summand p f (x,y) ∂unitVolume) = f x * clip (line p x) := by
  have h : (fun y => summand p f (x,y)) =
      (Iio (line p x)).indicator (fun _ => f x) := by
    funext y
    simp [summand,Set.indicator]
  have hi : NullSingletonClass unitVolume := by unfold unitVolume; infer_instance
  rw [h,integral_indicator measurableSet_Iio,setIntegral_const,measureReal_congr Iio_ae_eq_Iic,
    unitVolume_Iic,smul_eq_mul,mul_comm]

lemma prefix_limit {ξ : Measure ℝ} [IsProbabilityMeasure ξ] {ν : ProbabilityMeasure Pt}
    {A : ℕ → Finset Pt} {p : Pt} {u : ℕ → Pt}
    (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (ha : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν)) (ht : Tendsto u atTop (𝓝 p))
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => prefixSum (A n) (u n) f) atTop (𝓝 (∫ x, f x * clip (line p x) ∂ξ)) := by
  have ho : ∀ᵐ z ∂(ν : Measure Pt), z.2 ≠ line p z.1 := he.symm ▸ off_line ξ p
  have hlim := varying_integral ha (fun n => summand_meas (u n) f) (summand_meas p f)
    (ho.mono fun _ h => moving_summand ht h f) clip
  have hs (q z : Pt) : summand q f z ∈ Icc (0:ℝ) 1 := by
    unfold summand
    split
    · exact hf _
    · exact ⟨le_rfl,zero_le_one⟩
  have hi : Integrable (summand p f) (ξ.prod unitVolume) := by
    apply Integrable.of_bound (summand_meas _ _).aestronglyMeasurable 1
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hs _ _).1]
      exact (hs _ _).2
  simp only [clip_eq (hs _ _),he] at hlim
  rw [integral_prod _ hi] at hlim
  simp only [height_integral] at hlim
  refine hlim.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n hne
  exact empirical_integral hne id _

end
end BLBC.Sweep.Second
