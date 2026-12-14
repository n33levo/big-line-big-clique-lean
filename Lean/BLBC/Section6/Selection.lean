import BLBC.Section6.Interval

/-!
# Selecting a point, three columns and the diffuse coordinate law
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset BoundedContinuousFunction
open scoped NNReal
noncomputable section

lemma area_ne : NeZero area := by
  have : (volume : Measure Pt).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have hm : ((1/2,1/4) : Pt) ∈ Ω := by norm_num [Ω]
  have hp : 0 < (volume : Measure Pt) Ω := omega_open.measure_pos _ ⟨_,hm⟩
  constructor
  intro he
  apply hp.ne'
  rw [← Measure.restrict_apply_univ]
  exact congrArg (fun m : Measure Pt => m Set.univ) he

/-- Select the data used in the projective normalization. The resulting
sequence still consists of the original points with the original motions. -/
theorem select_typical_columns {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedAdmissible L t Δ)
    {ι : Type} [Countable ι] (f : ι → ℝ →ᵇ ℝ) (K : ι → ℝ≥0)
    (hf : ∀ i, LipschitzOnWith (K i) (f i) (Set.Icc 0 1)) :
    ∃ (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (w : ℕ → Pt → Pt)
      (F : ι → C(Pt,ℝ)) (q : Pt) (P : Measure Pt) (x z y : ℝ),
      (∀ n, Admissible L t Δ (A n) (D n)) ∧
      (∀ n, IsMotion (A n) (w n) ∧ ¬ IsProjectiveOn (A n) (w n)) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      (∀ i, ∀ S : Set Pt, IsCompact S → S ⊆ Ω →
        TendstoUniformlyOn (fun n => potential (A n) (f i)) (F i) atTop S) ∧
      q ∈ Ω ∧ IsFiniteMeasure P ∧ NullSingletonClass (rho P) ∧
      (∀ i, DifferentiableAt ℝ (F i) q ∧
        partials (F i) q = vectorIntegral (derivative P) (f i)) ∧
      (∀ᵐ r ∂rho P, Typical P r) ∧ ColumnRanks P x z y ∧ IsFiniteMeasure (diagonalLaw P x z y) ∧
      diagonalLaw P x z y ≠ 0 ∧
      NullSingletonClass (((rho P).restrict (Set.Ioo x y)).map (horizontal P x z y)) ∧
      NullSingletonClass ((diagonalLaw P x z y).map (horizontal P x z y)) := by
  have hnz := area_ne
  obtain ⟨B,A,D,w,μ,τ,F,_,_,ha,hw,hn,_,_,_,_,_,_,_,hl,hlim⟩ := first_limit hp hu f K hf
  have hΩ : ∀ᵐ q ∂area, q ∈ Ω := ae_restrict_mem omega_open.measurableSet
  obtain ⟨q,hq,ho,hgap,ht,hle,h0,h1,h2,hd,hr,_,_,_,hρ,_⟩ := (hΩ.and hlim).exists
  obtain ⟨x,z,y,hc⟩ := choose_columns hr ho hgap ht hle h0 h1 h2
  exact ⟨A,D,w,F,q,pairAt μ q,x,z,y,ha,hw,hn,hl,hq,inferInstance,hρ,hd,typical_ae hr ho,hc,
    hc.finite_diagonal,hc.diagonal_ne hr ho,hc.diffuse hr ho ht h0 h1 h2⟩

theorem select_columns {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedAdmissible L t Δ)
    {ι : Type} [Countable ι] (f : ι → ℝ →ᵇ ℝ) (K : ι → ℝ≥0)
    (hf : ∀ i, LipschitzOnWith (K i) (f i) (Set.Icc 0 1)) :
    ∃ (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (w : ℕ → Pt → Pt)
      (F : ι → C(Pt,ℝ)) (q : Pt) (P : Measure Pt) (x z y : ℝ),
      (∀ n, Admissible L t Δ (A n) (D n)) ∧
      (∀ n, IsMotion (A n) (w n) ∧ ¬ IsProjectiveOn (A n) (w n)) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      (∀ i, ∀ S : Set Pt, IsCompact S → S ⊆ Ω →
        TendstoUniformlyOn (fun n => potential (A n) (f i)) (F i) atTop S) ∧
      q ∈ Ω ∧ IsFiniteMeasure P ∧ NullSingletonClass (rho P) ∧
      (∀ i, DifferentiableAt ℝ (F i) q ∧
        partials (F i) q = vectorIntegral (derivative P) (f i)) ∧
      ColumnRanks P x z y ∧ IsFiniteMeasure (diagonalLaw P x z y) ∧
      diagonalLaw P x z y ≠ 0 ∧
      NullSingletonClass (((rho P).restrict (Set.Ioo x y)).map (horizontal P x z y)) ∧
      NullSingletonClass ((diagonalLaw P x z y).map (horizontal P x z y)) := by
  obtain ⟨A,D,w,F,q,P,x,z,y,ha,hw,hn,hl,hq,hp',hρ,hd,_,hc⟩ :=
    select_typical_columns hp hu f K hf
  exact ⟨A,D,w,F,q,P,x,z,y,ha,hw,hn,hl,hq,hp',hρ,hd,hc⟩

end
end BLBC.Sweep
