import BLBC.Section5.Lipschitz
import BLBC.Section4.Main
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Simultaneous compactness of weighted prefixes

Extend from each polygon with the original Lipschitz bound. Anchoring at
zero makes the family compact on compact subsets of the plane. Restricting
back to Ω then recovers the original potentials on each compact set.
-/
namespace BLBC.Sweep
open Classical Finset MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

def anchored (K : ℝ≥0) : Set C(Pt,ℝ) :=
  {g | LipschitzWith K g ∧ g 0 = 0}

lemma anchored_compact (K : ℝ≥0) : IsCompact (anchored K) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have he : ContinuousMap.toFun '' anchored K =
        {f : Pt → ℝ | LipschitzWith K f ∧ f 0 = 0} := by
      ext f
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact hg
      · rintro ⟨hf,hz⟩
        exact ⟨⟨f,hf.continuous⟩,⟨hf,hz⟩,rfl⟩
    rw [he]
    let S (x : Pt) := Set.Icc (-(K:ℝ)*‖x‖) (K*‖x‖)
    refine (isCompact_pi_infinite (s := S) (fun _ => isCompact_Icc)).of_isClosed_subset
      ((isClosed_setOfPred_lipschitzWith K).inter (isClosed_eq (continuous_apply 0) continuous_const)) ?_
    rintro f ⟨hf,hz⟩ x
    have h := hf.norm_sub_le x 0
    rw [hz,sub_zero,sub_zero,Real.norm_eq_abs] at h
    simpa only [S,Set.mem_Icc,neg_mul] using abs_le.mp h
  · apply UniformEquicontinuous.equicontinuous
    refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ?_
    refine ⟨ε / (K+1),by positivity,fun x y h g => ?_⟩
    refine ((g.property.1).dist_le_mul x y).trans_lt ?_
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < K+1)] at h
    nlinarith [dist_nonneg (x := x) (y := y)]

lemma potential_zero (P : Finset Pt) (f : ℝ → ℝ) : potential P f 0 = 0 := by
  by_cases h : ∃ c, represents P 0 c
  · obtain ⟨c,hc⟩ := h
    obtain ⟨⟨i,j,ht⟩,he⟩ := hc.choose
    have hp := card_pos.mpr ⟨i,(mem_pairs.mp ht.1).1⟩
    have hz := congrArg Prod.fst he
    change (∑ k ∈ P, coefficients P 0 k) / (P.card:ℝ) = 0 at hz
    have hsum := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
    have heq := (sum_eq_zero_iff_of_nonneg (fun k hk => (ht.2.1 k hk).1)).mp hsum
    unfold potential weighted
    rw [sum_eq_zero (fun k hk => by rw [heq k hk,zero_mul]),zero_div]
  · simp [potential,weighted,coefficients,h]

lemma extend_prefix (P : Finset Pt) (f : ℝ → ℝ) (K C : ℝ≥0)
    (hf : LipschitzOnWith K f (Set.Icc 0 1)) (hb : ∀ a ∈ Set.Icc (0:ℝ) 1, |f a| ≤ C) :
    ∃ g ∈ anchored (C+2*K), 2 ≤ P.card → Set.EqOn (potential P f) g (zonogon P) := by
  by_cases hn : 2 ≤ P.card
  · have hl : LipschitzOnWith (C+2*K) (potential P f) (zonogon P) := by
      rw [lipschitzOnWith_iff_dist_le_mul] at hf ⊢
      simp only [Real.dist_eq] at hf
      intro x hx y hy
      rw [Real.dist_eq]
      push_cast
      exact potential_lipschitz hn f K.coe_nonneg hf hb hx hy
    obtain ⟨g,hg,he⟩ := hl.extend_real
    have hzero : (0:Pt) ∈ zonogon P := by
      refine ⟨fun _ => 0,by simp [Box],?_⟩
      simp [massPoint]
    exact ⟨⟨g,hg.continuous⟩,⟨hg,(he hzero).symm.trans (potential_zero P f)⟩,fun _ => he⟩
  · exact ⟨0,⟨by simp [lipschitzWith_iff_dist_le_mul]; intros; positivity,rfl⟩,fun h => (hn h).elim⟩

/-- One subsequence for any countable family of Lipschitz tests.
The extensions and their compact-open convergence are retained for
distributional arguments. Rademacher applies simultaneously. -/
theorem prefix_limits {ι : Type} [Countable ι] (A : ℕ → Finset Pt)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (f : ι → ℝ → ℝ) (K C : ι → ℝ≥0)
    (hf : ∀ i, LipschitzOnWith (K i) (f i) (Set.Icc 0 1))
    (hb : ∀ i, ∀ a ∈ Set.Icc (0:ℝ) 1, |f i a| ≤ C i) :
    ∃ (φ : ℕ → ℕ) (F : ι → C(Pt,ℝ)) (U : ℕ → ι → C(Pt,ℝ)),
      StrictMono φ ∧ (∀ i, F i ∈ anchored (C i+2*K i)) ∧
      (∀ n i, U n i ∈ anchored (C i+2*K i)) ∧
      (∀ n i, 2 ≤ (A n).card → Set.EqOn (potential (A n) (f i)) (U n i) (zonogon (A n))) ∧
      (∀ i, Tendsto (fun n => U (φ n) i) atTop (𝓝 (F i))) ∧
      (∀ i, ∀ S : Set Pt, IsCompact S → S ⊆ Ω →
        TendstoUniformlyOn (fun n => potential (A (φ n)) (f i)) (F i) atTop S) ∧
      (∀ᵐ x ∂(volume : Measure Pt), ∀ i, DifferentiableAt ℝ (F i) x) := by
  choose U hu he using fun n i => extend_prefix (A n) (f i) (K i) (C i) (hf i) (hb i)
  have hc := isCompact_pi_infinite (s := fun i => anchored (C i+2*K i))
    (fun i => anchored_compact _)
  obtain ⟨F,hF,φ,hφ,ht⟩ := hc.tendsto_subseq (x := U) hu
  have hh := tendsto_pi_nhds.mp ht
  refine ⟨φ,F,U,hφ,hF,hu,he,hh,?_,?_⟩
  · intro i S hS hs
    apply (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp (hh i) S hS).congr
    have hn' := hn.comp hφ.tendsto_atTop
    filter_upwards [compact_inside (A := A ∘ φ) hS hs hn',
      hn'.eventually (eventually_ge_atTop 2)] with n hinside hp
    exact ((he _ _ hp).mono hinside).symm
  · let _ : (volume : Measure Pt).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      infer_instance
    exact ae_all_iff.mpr fun i => (hF i).1.ae_differentiableAt

end
end BLBC.Sweep
