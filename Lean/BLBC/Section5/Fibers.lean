import BLBC.Section5.Disintegration

/-!
# The pair measures relative to planar Lebesgue measure
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset BoundedContinuousFunction
open scoped NNReal ENNReal
noncomputable section

def scale (κ : Measure Pt) : ℝ≥0 := ((meanWidth κ)⁻¹).toNNReal

lemma scale_mul {κ : Measure Pt} (hp : 0 < meanWidth κ) :
    (scale κ : ℝ) * meanWidth κ = 1 := by
  rw [scale,Real.coe_toNNReal _ (by positivity),inv_mul_cancel₀ hp.ne']

variable (μ : Measure PairMark) [IsFiniteMeasure μ]

/-- The density of pair counts per unit area. This can have mass greater than one. -/
def pairAt (q : Pt) : Measure Pt := scale (μ.condKernel q) • μ.condKernel q

instance (q : Pt) : IsFiniteMeasure (pairAt μ q) := by unfold pairAt; infer_instance

variable {μ}

omit [IsFiniteMeasure μ] in
lemma area_ac (ha : (μ.withDensity gapDensity).map Prod.fst = volume.restrict Ω) :
    volume.restrict Ω ≪ μ.fst := by
  rw [← ha]
  exact (withDensity_absolutelyContinuous _ _).map measurable_fst

lemma pairAt_order (ho : ∀ᵐ z ∂μ, 0 < z.2.1 ∧ z.2.1 < z.2.2 ∧ z.2.2 < 1)
    (ha : (μ.withDensity gapDensity).map Prod.fst = volume.restrict Ω) :
    ∀ᵐ q ∂volume.restrict Ω, ∀ᵐ p ∂pairAt μ q, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 := by
  filter_upwards [(area_ac ha).ae_le (cond_order ho)] with q hq
  exact (Measure.smul_absolutelyContinuous (c := (scale (μ.condKernel q) : ℝ≥0∞))).ae_le hq

lemma pairAt_width (ho : ∀ᵐ z ∂μ, 0 < z.2.1 ∧ z.2.1 < z.2.2 ∧ z.2.2 < 1)
    (ha : (μ.withDensity gapDensity).map Prod.fst = volume.restrict Ω) :
    ∀ᵐ q ∂volume.restrict Ω, (∫ p, p.2 - p.1 ∂pairAt μ q) = 1 := by
  filter_upwards [(area_ac ha).ae_le (cond_order ho),pairAt_order ho ha] with q hq hp
  rw [integral_congr_ae (show (fun p : Pt => p.2 - p.1) =ᵐ[pairAt μ q] width from
    hp.mono fun p h => (width_eq h).symm),pairAt,integral_smul_nnreal_measure,NNReal.smul_def,
    smul_eq_mul]
  exact scale_mul (meanWidth_pos hq)

lemma area_density (ho : ∀ᵐ z ∂μ, 0 < z.2.1 ∧ z.2.1 < z.2.2 ∧ z.2.2 < 1)
    (ha : (μ.withDensity gapDensity).map Prod.fst = volume.restrict Ω) :
    volume.restrict Ω =
      μ.fst.withDensity (fun q => ENNReal.ofReal (meanWidth (μ.condKernel q))) := by
  ext E hE
  have hm : Measurable (fun z : PairMark => ENNReal.ofReal (width z.2)) := by
    unfold width; fun_prop
  rw [← ha,Measure.map_apply measurable_fst hE,withDensity_apply _ (measurable_fst hE),
    withDensity_apply _ hE]
  have he : gapDensity =ᵐ[μ] (fun z => ENNReal.ofReal (width z.2)) :=
    ho.mono fun z hz => congrArg ENNReal.ofReal (width_eq hz).symm
  rw [lintegral_congr_ae (ae_restrict_of_ae he),← lintegral_indicator (measurable_fst hE),
    ← Measure.lintegral_condKernel (hm.indicator (measurable_fst hE)),← lintegral_indicator hE]
  apply lintegral_congr
  intro q
  by_cases hq : q ∈ E
  · simp only [Set.indicator,Set.mem_preimage,hq,ite_true,meanWidth,
      ofReal_integral_eq_lintegral_ofReal (width_integrable _) (Eventually.of_forall
        (fun p => (width_bounds p).1))]
  · simp [Set.indicator,hq]

lemma measurable_meanWidth (μ : Measure PairMark) [IsFiniteMeasure μ] :
    Measurable (fun q => meanWidth (μ.condKernel q)) := by
  have h : Measurable (fun p => ENNReal.ofReal (width p)) := by unfold width; fun_prop
  have hmeas := (h.lintegral_kernel (κ := μ.condKernel)).ennreal_toReal
  simp only [meanWidth,integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun p => (width_bounds p).1)) (width_integrable _).1]
  exact hmeas

lemma measurable_scale (μ : Measure PairMark) [IsFiniteMeasure μ] :
    Measurable (fun q => (scale (μ.condKernel q) : ℝ≥0∞)) :=
  (measurable_meanWidth μ).inv.real_toNNReal.coe_nnreal_ennreal

/-- Disintegration over area, valid on arbitrary measurable sets of position and ranks. -/
theorem pairAt_integral (ho : ∀ᵐ z ∂μ, 0 < z.2.1 ∧ z.2.1 < z.2.2 ∧ z.2.2 < 1)
    (ha : (μ.withDensity gapDensity).map Prod.fst = volume.restrict Ω)
    {S : Set PairMark} (hs : MeasurableSet S) :
    (∫⁻ q, pairAt μ q {p | (q,p) ∈ S} ∂volume.restrict Ω) = μ S := by
  have hm : Measurable (fun q => ENNReal.ofReal (meanWidth (μ.condKernel q))) :=
    (measurable_meanWidth μ).ennreal_ofReal
  have h : Measurable (fun q => pairAt μ q {p | (q,p) ∈ S}) :=
    (measurable_scale μ).mul (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
      (κ := μ.condKernel) hs)
  rw [area_density ho ha,lintegral_withDensity_eq_lintegral_mul _ hm h,
    ← Measure.lintegral_condKernel_mem hs]
  apply lintegral_congr_ae
  filter_upwards [cond_order ho] with q hq
  change ENNReal.ofReal (meanWidth (μ.condKernel q)) *
    ((scale (μ.condKernel q) : ℝ≥0∞) * _) = _
  have hp := meanWidth_pos hq
  rw [← mul_assoc,mul_comm (ENNReal.ofReal _),← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity),scale_mul hp,ENNReal.ofReal_one,one_mul]

  rfl

/-- A single null set suffices for all tests and all determinants. -/
theorem pointwise_determinants {L : ℕ} {A : ℕ → Finset Pt} {ν : FiniteMeasure PairMark}
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hL : ∀ n, LineBound (A n) L)
    (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 ν))
    {ι : Type} [Countable ι] (f : ι → ℝ →ᵇ ℝ) (K : ι → ℝ≥0)
    (hf : ∀ i, LipschitzOnWith (K i) (f i) (Set.Icc 0 1)) :
    ∃ (ψ : ℕ → ℕ) (F : ι → C(Pt,ℝ)), StrictMono ψ ∧
      (∀ i, LipschitzWith (‖f i‖₊ + 2*K i) (F i)) ∧
      (∀ i, ∀ S : Set Pt, IsCompact S → S ⊆ Ω →
        TendstoUniformlyOn (fun n => potential (A (ψ n)) (f i)) (F i) atTop S) ∧
      ∀ᵐ q ∂volume.restrict Ω, (∀ i, DifferentiableAt ℝ (F i) q) ∧
        ∀ i j, bracket (pairAt ν q) (f i) (f j) = det2 (partials (F i) q) (partials (F j) q) := by
  obtain ⟨ψ,F,hψ,hF,hl,hd,ht⟩ := tested_determinants hn hL hμ f K hf
  have ho := ordered_ae (rank_marginal hn hμ)
  have ha := area_identity hL hn hμ
  refine ⟨ψ,F,hψ,hF,hl,?_⟩
  have h (i j : ι) : ∀ᵐ q ∂volume.restrict Ω,
      bracket (pairAt ν q) (f i) (f j) = det2 (partials (F i) q) (partials (F j) q) := by
    have he := localize_det ho ha (hF i) (hF j) (f i) (f j) (ht i j)
    filter_upwards [(area_ac ha).ae_le he,(area_ac ha).ae_le (cond_order ho),
      ae_restrict_mem omega_open.measurableSet] with q hq hp hΩ
    rw [pairAt,bracket,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,← bracket,
      hq hΩ,← mul_assoc,scale_mul (meanWidth_pos hp),one_mul]
  exact (ae_restrict_of_ae hd).and (ae_all_iff.mpr fun i => ae_all_iff.mpr (h i))

end
end BLBC.Sweep
