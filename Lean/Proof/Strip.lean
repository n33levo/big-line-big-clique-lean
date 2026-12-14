import Paper.Assemble
import Paper.Field

/-! Page 31. Choose one measurable representative for the countable
exhaustion. Outside the good sets we use zero. Fubini and the shear
transfer the original equation to this representative. -/
namespace BLBC.Sweep.Fields.AsWritten
open Classical MeasureTheory Filter Topology Set Second
open BLBC.Submission
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 3400

def OnStrips (w : Pt → Pt) : Prop :=
  ∀ n : ℕ, ∃ M : ℝ, ∀ x y : ℝ, y ∈ Strip (radius n) → ‖w (x,y)‖ ≤ M

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ] {f w : Pt → Pt}

theorem representative (hx : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (hw : Measurable w) (he : eq_14_1 ξ w) (hc : ∀ᵐ x ∂ξ, Column f w x) :
    ∃ W : Pt → Pt, Measurable W ∧ OnStrips W ∧
      (∀ᵐ x ∂ξ, Column f W x) ∧ w =ᵐ[ξ.prod unitVolume] W := by
  have h (n : ℕ) : ∃ M : ℝ, ∀ᵐ z ∂ξ.prod (volume.restrict (Strip (radius n))), ‖w z‖ ≤ M := by
    apply PaperMatched.BLBC.Submission.lemma_14_2 hx hw he _ isCompact_Icc
    intro y hy
    exact ⟨by linarith [hy.1,radius_pos n],by linarith [hy.2,radius_pos n]⟩
  choose M hM using h
  let S (n : ℕ) := {z : Pt | z.2 ∈ Strip (radius n) → ‖w z‖ ≤ M n}
  have hs (n : ℕ) : MeasurableSet (S n) := by
    simp only [S, imp_iff_not_or,Set.ofPred_or]
    exact (measurable_snd measurableSet_Icc).compl.union (measurableSet_le hw.norm measurable_const)
  let A := ⋂ n, S n
  have ha : MeasurableSet A := MeasurableSet.iInter hs
  let W := A.indicator w
  have hm : Measurable W := hw.indicator ha
  have hg : ∀ᵐ x ∂ξ, ∀ᵐ y ∂(volume : Measure ℝ), (x,y) ∈ A := by
    have hu (n : ℕ) : ∀ᵐ x ∂ξ, ∀ᵐ y ∂(volume : Measure ℝ), (x,y) ∈ S n := by
      filter_upwards [Measure.ae_ae_of_ae_prod (hM n)] with x h
      exact (ae_restrict_iff' measurableSet_Icc).mp h
    filter_upwards [ae_all_iff.mpr hu] with x h
    filter_upwards [ae_all_iff.mpr h] with y hy
    exact mem_iInter.mpr hy
  refine ⟨W,hm,?_,?_,?_⟩
  · intro n
    refine ⟨max (M n) 0, fun x y hy => ?_⟩
    by_cases hz : (x,y) ∈ A
    · rw [show W (x,y) = w (x,y) from Set.indicator_of_mem hz _]
      exact ((mem_iInter.mp hz n : (x,y) ∈ S n) hy).trans (le_max_left _ _)
    · rw [show W (x,y) = 0 from Set.indicator_of_notMem hz _,norm_zero]
      exact le_max_right _ _
  · filter_upwards [hc,hg] with x hcol hx'
    refine ⟨hcol.1,?_⟩
    filter_upwards [hcol.2, line_ae x hx'] with p hp hy hd
    rw [show W (x,line p x) = w (x,line p x) from Set.indicator_of_mem hy _]
    exact hp hd
  · apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hw hm)).mpr
    filter_upwards [hg] with x hh
    filter_upwards [ae_restrict_of_ae hh] with y hy
    exact (Set.indicator_of_mem hy w).symm

omit [NullSingletonClass ξ] [IsProbabilityMeasure ξ] in
lemma ready (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) (hb : OnStrips w) :
    ∀ᵐ x ∂ξ, Ready f w x := by
  filter_upwards [hc] with x hx
  refine ⟨hx,fun n => ?_⟩
  obtain ⟨M,hM⟩ := hb n
  apply (integrable_indicator_iff (s := Strip (radius n)) measurableSet_Icc).mpr
  exact IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    (hw.comp measurable_prodMk_left).aestronglyMeasurable M
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall (hM x)))

end
end BLBC.Sweep.Fields.AsWritten
