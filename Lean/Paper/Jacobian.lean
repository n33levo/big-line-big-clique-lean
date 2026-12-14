import Paper.FirstMoment

/-! The two limits on a single subsequence. Form the gradient by linear
testing first, then identify the signed product by the Jacobian test. -/
namespace BLBC.Sweep.Paper
open BoundedContinuousFunction
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 3000
variable {L : ℕ} {ι : Type}


lemma disintegrate {μ : Measure PairMark} [IsFiniteMeasure μ]
    (ho : ∀ᵐ z ∂μ, 0 < z.2.1 ∧ z.2.1 < z.2.2 ∧ z.2.2 < 1)
    (ha : (μ.withDensity gapDensity).map Prod.fst = volume.restrict Ω)
    {U V : Pt → ℝ} {C D : ℝ≥0} (hu : LipschitzWith C U) (hv : LipschitzWith D V)
    (f g : ℝ →ᵇ ℝ) (ht : ∀ (φ : Pt →ᵇ ℝ) {K : ℝ≥0}, LipschitzWith K φ →
      HasCompactSupport (⇑φ) → tsupport (⇑φ) ⊆ Ω →
      (∫ q, φ q * det2 (partials U q) (partials V q)) =
        ∫ z, φ z.1 * wedge f g z.2.1 z.2.2 ∂μ) :
    ∀ᵐ q ∂volume.restrict Ω, bracket (pairAt μ q) f g = det2 (partials U q) (partials V q) := by
  have he := localize_det ho ha hu hv f g ht
  filter_upwards [(area_ac ha).ae_le he,(area_ac ha).ae_le (cond_order ho),
    ae_restrict_mem omega_open.measurableSet] with q hq hp hΩ
  rw [pairAt,bracket,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,← bracket,
    hq hΩ,← mul_assoc,scale_mul (meanWidth_pos hp),one_mul]

theorem gradient_and_jacobian {L : ℕ} {A : ℕ → Finset Pt} {ν : FiniteMeasure PairMark}
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hL : ∀ n, LineBound (A n) L)
    (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 ν))
    {ι : Type} [Countable ι] (f : ι → ℝ →ᵇ ℝ) (K : ι → ℝ≥0)
    (hf : ∀ i, LipschitzOnWith (K i) (f i) (Set.Icc 0 1)) :
    ∃ (ψ : ℕ → ℕ) (F : ι → C(Pt,ℝ)), StrictMono ψ ∧
      (∀ i, LipschitzWith (‖f i‖₊ + 2*K i) (F i)) ∧
      (∀ i, ∀ S : Set Pt, IsCompact S → S ⊆ Ω →
        TendstoUniformlyOn (fun n => potential (A (ψ n)) (f i)) (F i) atTop S) ∧
      ∀ᵐ q ∂volume.restrict Ω, (∀ i, DifferentiableAt ℝ (F i) q) ∧
        (∀ i, moment (pairAt ν q) (f i) = partials (F i) q) ∧
        ∀ i j, bracket (pairAt ν q) (f i) (f j) = det2 (partials (F i) q) (partials (F j) q) := by
  obtain ⟨ψ,F,U,hψ,hF,hU,he,ht,hl,hd⟩ :=
    prefix_limits A hn (fun i => ⇑(f i)) K (fun i => ‖f i‖₊) hf
      (fun i x _ => norm_coe_le_norm _ _)
  have ho := ordered_ae (rank_marginal hn hμ)
  have ha := area_identity hL hn hμ
  refine ⟨ψ,F,hψ,fun i => (hF i).1,hl,?_⟩
  have lin (i : ι) : ∀ᵐ q ∂volume.restrict Ω, moment (pairAt ν q) (f i) = partials (F i) q := by
    have hx := disintegrate ho ha (hF i).1 ymap.lipschitzWith (f i) (coord true)
      (fun φ _ hφ hs hΩ => x_limit (A := A ∘ ψ) (hn.comp hψ.tendsto_atTop)
        (fun n => hL (ψ n)) (hμ.comp hψ.tendsto_atTop) (U := fun n => U (ψ n) i)
        (fun n => hU (ψ n) i) (hF i) (ht i) (f i) (fun n => he (ψ n) i) φ hφ hs hΩ)
    have hy := disintegrate ho ha xmap.lipschitzWith (hF i).1 (coord false) (f i)
      (fun φ _ hφ hs hΩ => y_limit (A := A ∘ ψ) (hn.comp hψ.tendsto_atTop)
        (fun n => hL (ψ n)) (hμ.comp hψ.tendsto_atTop) (U := fun n => U (ψ n) i)
        (fun n => hU (ψ n) i) (hF i) (ht i) (f i) (fun n => he (ψ n) i) φ hφ hs hΩ)
    filter_upwards [hx,hy] with q h₁ h₂
    exact Prod.ext (h₁.trans (xcomp _ _)) (h₂.trans (ycomp _ _))
  have jac (i j : ι) : ∀ᵐ q ∂volume.restrict Ω,
      bracket (pairAt ν q) (f i) (f j) = det2 (partials (F i) q) (partials (F j) q) := by
    apply disintegrate ho ha (hF i).1 (hF j).1
    intro φ B hφ hs hΩ
    exact determinant_limit (A := A ∘ ψ) (hn.comp hψ.tendsto_atTop) (fun n => hL (ψ n))
      (hμ.comp hψ.tendsto_atTop) (U := fun n => U (ψ n) i) (V := fun n => U (ψ n) j)
      (fun n => hU (ψ n) i) (fun n => hU (ψ n) j) (hF i) (hF j) (ht i) (ht j)
      (f i) (f j) (fun n => he (ψ n) i) (fun n => he (ψ n) j) φ hφ hs hΩ
  exact (ae_restrict_of_ae hd).and ((ae_all_iff.mpr lin).and
    (ae_all_iff.mpr fun i => ae_all_iff.mpr (jac i)))

theorem lemma_6_1 {L : ℕ} {A : ℕ → Finset Pt} {μ : FiniteMeasure PairMark}
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hL : ∀ n, LineBound (A n) L)
    (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 μ)) [Countable ι]
    (f : ι → ℝ →ᵇ ℝ) (K : ι → ℝ≥0)
    (hf : ∀ i, LipschitzOnWith (K i) (f i) (Set.Icc 0 1)) :
    ∃ (ψ : ℕ → ℕ) (F : ι → C(Pt,ℝ)), StrictMono ψ ∧
      (∀ i, LipschitzWith (‖f i‖₊ + 2*K i) (F i)) ∧
      (∀ i, ∀ S : Set Pt, IsCompact S → S ⊆ Ω →
        TendstoUniformlyOn (fun n => potential (A (ψ n)) (f i)) (F i) atTop S) ∧
      ∀ᵐ q ∂volume.restrict Ω,
        (∀ i, DifferentiableAt ℝ (F i) q ∧
          partials (F i) q = vectorIntegral (derivative (pairAt μ q)) (f i)) ∧
        Rectangles (pairAt μ q) ∧
        (exterior (derivative (pairAt μ q))).restrict {p | p.1 < p.2} =
          (pairAt μ q).toSignedMeasure := by
  obtain ⟨ψ,F,hψ,hF,hl,hd⟩ :=
    gradient_and_jacobian hn hL hμ (augment f) (augmentK K) (augment_lip hf)
  refine ⟨ψ,fun i => F (.inl i),hψ,fun i => hF (.inl i),fun i => hl (.inl i),?_⟩
  have ho := pairAt_order (ordered_ae (rank_marginal hn hμ)) (area_identity hL hn hμ)
  filter_upwards [hd,ho,ae_restrict_mem omega_open.measurableSet] with q hq hp hΩ
  let v := fun i => partials (F i) q
  have hc (b : Bool) : v (.inr (.inl b)) = if b then (0,1) else (1,0) :=
    coord_partials (A := A ∘ ψ) (hn.comp hψ.tendsto_atTop) b (hl (.inr (.inl b))) hΩ
  have hr : Rectangles (pairAt μ q) := by
    have hm := hq.2.1
    apply rectangles_of_ramps ((hm (.inr (.inl false))).trans (hc false))
    intro a n b m
    let i : Augment ι := .inr (.inr (.inl (a,n)))
    let j : Augment ι := .inr (.inr (.inl (b,m)))
    exact (hq.2.2 i j).trans (congrArg₂ det2 (hm i).symm (hm j).symm)
  refine ⟨fun i => ⟨hq.1 (.inl i),?_⟩,hr,exterior_restrict hr hp⟩
  rw [vectorIntegral_eq]
  exact (hq.2.1 (.inl i)).symm


end
end BLBC.Sweep.Paper
