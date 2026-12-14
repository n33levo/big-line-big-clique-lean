import Paper.Projection

/-! Differentiate inside the closed two-dimensional subspace of L²(ξ).
Identify the derivative with the scalar derivative on almost every column
by extracting an a.e. convergent sequence of difference quotients. -/
namespace BLBC.Sweep.Fields.Paper
open Classical MeasureTheory Filter Topology Set Metric Second Manuscript
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 3200
variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {f w : Pt → Pt} {n : ℕ} {a c : ℝ}


def inject (A B : Hilbert ξ) : Pt →ₗ[ℝ] Hilbert ξ where
  toFun p := p.1 • A + p.2 • B
  map_add' p q := by simp [add_smul]; abel
  map_smul' r p := by simp [smul_add,smul_smul]

omit [NullSingletonClass ξ] [IsProbabilityMeasure ξ] in
lemma inject_rep {A B : Hilbert ξ} (hA : ∀ᵐ x ∂ξ, A x = 1) (hB : ∀ᵐ x ∂ξ, B x = x)
    (p : Pt) : ∀ᵐ x ∂ξ, inject A B p x = line p x := by
  filter_upwards [hA,hB,Lp.coeFn_add (p.1 • A) (p.2 • B),
      Lp.coeFn_smul p.1 A,Lp.coeFn_smul p.2 B] with x h₁ h₂ h₃ h₄ h₅
  change (p.1 • A + p.2 • B) x = _
  rw [h₃,Pi.add_apply,h₄,h₅,Pi.smul_apply,Pi.smul_apply,h₁,h₂,smul_eq_mul,
    smul_eq_mul,mul_one]
  rfl

omit [NullSingletonClass ξ] [IsProbabilityMeasure ξ] in
theorem strong_derivative {F : ℝ → Hilbert ξ} {G H : Row} {E : Submodule ℝ (Hilbert ξ)}
    (he : IsClosed (E : Set (Hilbert ξ)))
    (hF : ContDiff ℝ ∞ F)
    (h : ∀ c ∈ slopes n, F c ∈ E ∧ ∀ᵐ x ∂ξ, F c x = G x c)
    (hd : ∀ᵐ x ∂ξ, ∀ c, HasDerivAt (G x) (H x c) c) :
    ∀ c ∈ slopes n, deriv F c ∈ E ∧ ∀ᵐ x ∂ξ, deriv F c x = H x c := by
  intro c hc
  have ht := hasDerivAt_iff_tendsto_slope.mp
    (((contDiff_infty_iff_deriv.mp hF).1 c).hasDerivAt)
  have hg : ∀ᶠ t in 𝓝[≠] c, t ∈ slopes n :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hc)
  constructor
  · apply he.mem_of_tendsto ht
    filter_upwards [hg] with t ht'
    rw [slope_def_module]
    exact E.smul_mem _ (E.sub_mem (h _ ht').1 (h _ hc).1)
  obtain ⟨s,hs,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae'
  have ha (j : ℕ) : ∀ᵐ x ∂ξ, s j ∈ slopes n →
      _root_.slope F c (s j) x = _root_.slope (G x) c (s j) := by
    by_cases hj : s j ∈ slopes n
    · filter_upwards [(h (s j) hj).2,(h c hc).2,Lp.coeFn_sub (F (s j)) (F c),
        Lp.coeFn_smul (s j-c)⁻¹ (F (s j) - F c)] with x hx hy hz hw _
      rw [slope_def_module,slope_def_module,hw,Pi.smul_apply,hz,Pi.sub_apply,hx,hy]
    · exact ae_of_all _ fun x h => (hj h).elim
  filter_upwards [hd,hlim,ae_all_iff.mpr ha] with x hx h' h''
  exact tendsto_nhds_unique (h'.congr' ((hs.eventually hg).mono fun j hj => h'' j hj))
    ((hasDerivAt_iff_tendsto_slope.mp (hx c)).comp hs)

end
end BLBC.Sweep.Fields.Paper
