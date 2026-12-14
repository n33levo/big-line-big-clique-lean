import Proof.Visible
import Proof.Canonical
import Proof.Averages
import BLBC.Section8.SquareLimit
import Proof.Boundary
import Proof.Functional
import Paper.Linear

/-! Pages 21–22. One diagonal extraction for both types of observables.
Allow every rectangular union of rational grid cells and arbitrary
partial cells in the surrounding strip. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1700000


open Spatial BLBC.Sweep.Local.Manuscript Jacobian.Paper BLBC.Sweep.Local.Paper
open Jacobian.Paper renaming coord → gradComp
attribute [local instance] Jacobian.Manuscript.haar

abbrev Choice := ℕ ⊕ (Test × Bool)
def observable : Choice → Process → ℝ
  | .inl j => readCell (checks j)
  | .inr p => cellDerivative p.1 p.2

def boundCell : Choice → Process → ℝ
  | .inl j => fun ω => population ω * ‖checks j‖
  | .inr p => fun _ => (bound p.1 : ℝ)

def portion (s : Set Pt) : Choice → Process → ℝ
  | .inl j => fun ω => ∑ k ∈ Finset.range (size ω 0),
      if offset (ω.2.1 0 k) ∈ s then checks j (detail ω k) else 0
  | .inr p => fun ω => ∫ x in unitCell ∩ s, gradComp p.2 (U p.1 ω) x

lemma portion_empty (i : Choice) (ω : Process) : portion ∅ i ω = 0 := by
  cases i <;> simp [portion]

lemma portion_le (s : Set Pt) (i : Choice) (ω : Process) :
    |portion s i ω| ≤ ‖boundCell i ω‖ := by
  cases i with
  | inl j =>
    unfold portion boundCell
    rw [← Real.norm_eq_abs]
    apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ _k ∈ Finset.range (size ω 0), ‖checks j‖)
    · refine sum_le_sum fun k _ => ?_
      split
      · exact (checks j).norm_coe_le_norm _
      simp
    rw [sum_const,card_range,nsmul_eq_mul]
    exact le_abs_self _
  | inr p =>
    have h₀ : window 0 = unitCell := by simp [window, vector_zero]
    have hle : volume (unitCell ∩ s) ≤ 1 := by
      apply (measure_mono Set.inter_subset_left).trans
      rw [← h₀,window_volume]
    let _ : IsFiniteMeasure (volume.restrict (unitCell ∩ s)) :=
      ⟨by simpa using hle.trans_lt ENNReal.one_lt_top⟩
    unfold portion boundCell
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le_const (ae_of_all _ (coord_bd p.2 (U_lip p.1 ω)))).trans
    have hv : (volume.restrict (unitCell ∩ s)).real Set.univ ≤ 1 := by
      simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top hle
    exact (mul_le_of_le_one_right (by positivity) hv).trans (le_abs_self _)

variable {π : ProbabilityMeasure Process} [IsFiniteMeasure (average π)]
  (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))

def RectLimits (π : ProbabilityMeasure Process) (ω : Process) (φ : ℕ → ℕ) :=
  ∀ (i : Choice) (d : ℕ) (g : Grid) (p q : ℕ) (S : ℕ → ℕ × ℕ → Set Pt),
    Tendsto (fun k =>
      let a := width d (φ k) * (p+1)
      let b := width d (φ k) * (q+1)
      let z := width d (φ k) • g
      Spatial.rect shift a b z (observable i) ω +
        (a:ℝ)⁻¹ * (b:ℝ)⁻¹ * ∑ ij ∈ fringe a b, portion (S (φ k) ij) i (shift (rim z ij) ω))
      atTop (𝓝 ((π : Measure Process)[observable i | invariant shift] ω))

include ht in
theorem common_sequence : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ᵐ ω ∂(π : Measure Process), RectLimits π ω φ := by
  have hi (i : Choice) : Integrable (observable i) (π : Measure Process) := by
    cases i with
    | inl j => exact readCell_int population_int _
    | inr p =>
      rw [observable,cellDerivative_eq]
      exact flux_int π _ _
  have hb (i : Choice) : Integrable (boundCell i) (π : Measure Process) := by
    cases i with
    | inl j => exact (population_int (π := π)).mul_const _
    | inr p => exact integrable_const _
  let I := Choice × ℕ × Grid
  obtain ⟨φ,hφ,hω⟩ := all_rectangles ht shift_zero shift_add
    (fun j : I => observable j.1) (fun j => boundCell j.1)
    (fun j => hi j.1) (fun j => hb j.1) (fun j => width j.2.1)
    (fun j n => width j.2.1 n • j.2.2) (fun _ => width_limit _)
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hω] with ω h i d g p q S
  exact h (i,d,g) p q
    (fun n ij => portion (S n ij) i (shift (rim (width d n • g) ij) ω))
    (fun _ _ => portion_le _ _ _)

variable {ω : Process} {φ : ℕ → ℕ}

omit [IsFiniteMeasure (average π)] in
lemma whole_cell_limit (hw : RectLimits π ω φ) (i : Choice) (d : ℕ) (g : Grid) :
    Tendsto (fun n => Spatial.rect shift (width d (φ n)) (width d (φ n)) (width d (φ n) • g)
      (observable i) ω) atTop (𝓝 ((π : Measure Process)[observable i | invariant shift] ω)) := by
  simpa only [zero_add,mul_one,portion_empty,sum_const_zero,mul_zero,add_zero]
    using hw i d g 0 0 (fun _ _ => ∅)

variable {ξ : Measure ℝ}
  (hs : ∀ g, MeasurePreserving (τ g) (canonicalLaw π) (canonicalLaw π))
  (hvalid : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ properMarks ξ ω)

include ht hs hvalid in
theorem mark_squares (h : ∀ᵐ ω ∂(π : Measure Process), RectLimits π ω φ) :
    ∀ᵐ ω ∂(π : Measure Process), IsFiniteMeasure (component π ω) ∧
      OnSquares ω φ (component π ω) := by
  filter_upwards [h,canonical_riesz ht hs hvalid] with ω hω hν
  obtain ⟨heq,hf,he,_⟩ := hν
  refine ⟨hf,fun d g f => ?_⟩
  let ν := fun k => (squareSample ω d g (φ k) : Measure Details)
  let _ : ∀ k, IsFiniteMeasure (ν k) := fun k => (squareSample ω d g (φ k)).property
  refine continuous_tests (ν := ν) (μ := component π ω) ?_ f
  intro j
  rw [show (∫ z, checks j z ∂component π ω) = evaluations π ω (rationalCheck j)
    from (he (rationalCheck j)).trans (heq _)]
  exact (whole_cell_limit hω (.inl j) d g).congr'
    (.of_forall fun k => (batch_integral ω _ _ (checks j)).symm)

omit [IsFiniteMeasure (average π)] in
theorem gradient_squares (hφ : StrictMono φ) (hw : RectLimits π ω φ) (i : Test) d (g : Grid) b :
    Tendsto (fun k => ∫ x in smallCell d g, gradComp b (blow i ω (φ k).factorial) x)
      atTop (𝓝 (volume.real (smallCell d g) * Manuscript.gradient π i b ω)) := by
  apply ((whole_cell_limit hw (.inr (i,b)) d g).const_mul (volume.real (smallCell d g))).congr'
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (denom d))]
    with k hk using (square_identity i b ω g hk).symm

omit [IsFiniteMeasure (average π)] in
theorem gradient_limits (hφ : StrictMono φ) (hw : RectLimits π ω φ) :
    OnCompacts ω φ (fun i => Manuscript.G π i ω) := by
  intro i
  have hω := gradient_squares hφ hw
  let X := fun k => (⟨blow i ω (φ k).factorial,(blow_lip _ _ _).continuous⟩ : C(Pt,ℝ))
  have hx (k) : X k ∈ anchored (bound i) :=
    ⟨blow_lip _ _ _,by simp [X,blow,U_zero]⟩
  suffices Tendsto X atTop (𝓝 (⟨evalGrad (Manuscript.G π i ω),(evalGrad (Manuscript.G π i ω)).continuous⟩ : C(Pt,ℝ))) from
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp this
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨Y,hY,ms,hms,hy⟩ := (anchored_compact _).tendsto_subseq (x := X ∘ ns) (fun j => hx _)
  have hσ := hns.comp hms.tendsto_atTop
  have e : Y = (⟨evalGrad (Manuscript.G π i ω),(evalGrad (Manuscript.G π i ω)).continuous⟩ : C(Pt,ℝ)) := by
    ext x
    apply affine hY.1 hY.2
    intro b a ha
    have h := BLBC.Sweep.Local.Paper.distribution b (fun k => blow_lip i ω (φ k).factorial)
      (fun d g => hω i d g b) ha
    have hh := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hy
    have h' := weak_star b (fun k => blow_lip i ω (φ (ns (ms k))).factorial) hY.1 hh ha
    have he := tendsto_nhds_unique h' (h.comp hσ)
    cases b <;> exact he
  exact ⟨ms,e ▸ hy⟩

include ht hs hvalid in
theorem joint_averages :
    Visible.MeanTests π ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂(π : Measure Process), IsFiniteMeasure (component π ω) ∧
        ScaledThree ω φ (component π ω) ∧ OnPlane ω φ (component π ω) ∧
        OnCompacts ω φ (fun i => Visible.G π i (Visible.read ω)) := by
  obtain ⟨φ,hφ,ha⟩ := common_sequence ht
  refine ⟨Visible.three_means ht hs hvalid,φ,hφ,?_⟩
  filter_upwards [ha,mark_squares ht hs hvalid ha,hvalid,projectedG_eq ht hs,Visible.G_eq ht hs]
    with ω hw hm hv hg hvis
  have := hm.1
  have hplane := scaled_vague hv.1 hv.2 hφ hm.2
  refine ⟨hm.1,equation_11_2 hplane,hplane,?_⟩
  rw [funext hvis,funext hg]
  exact gradient_limits hφ hw

end
end BLBC.Sweep.Local.AsWritten
