import BLBC.Section10.Closure

/-! # Pages 30 to 32. From the line-by-line equation to one projective field. -/
noncomputable section
namespace BLBC.Submission
open MeasureTheory Set Sweep Sweep.Second Sweep.Fields

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {w : Pt → Pt}

/-- Equation (14.1) with the quantifiers in the order printed in the PDF.
The coefficients are the measurable versions supplied by Lemma 14.1. -/
def eq_14_1 (ξ : Measure ℝ) (w : Pt → Pt) : Prop :=
  ∃ α β : Pt → ℝ, Measurable α ∧ Measurable β ∧
    ∀ᵐ p ∂(volume.restrict domain), ∀ᵐ x ∂ξ,
      (w (x,p.1 + p.2*x)).2 - p.2 * (w (x,p.1 + p.2*x)).1 = α p + β p * x

omit [NullSingletonClass ξ] in
private theorem columns (hx : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hw : Measurable w)
    (h : eq_14_1 ξ w) : ∃ f, ∀ᵐ x ∂ξ, Column f w x := by
  obtain ⟨α,β,hα,hβ,he⟩ := h
  let f : Pt → Pt := fun p => (β p,α p)
  let good := fun (p : Pt) (x : ℝ) => p ∈ domain →
    transverse p.2 (w (x,line p x)) = lineHeight (f p) x
  have hmeas : MeasurableSet {z : Pt × ℝ | good z.1 z.2} := by
    have ha : MeasurableSet {z : Pt × ℝ |
        transverse z.1.2 (w (z.2,line z.1 z.2)) = lineHeight (f z.1) z.2} := by
      simp only [transverse, line, lineHeight, f]
      apply measurableSet_eq_fun <;> fun_prop
    simp only [good, imp_iff_not_or, Set.ofPred_or]
    exact (measurable_fst domain_open.measurableSet).compl.union ha
  have ha : ∀ᵐ p ∂(volume : Measure Pt), ∀ᵐ x ∂ξ, good p x := by
    filter_upwards [(ae_restrict_iff' domain_open.measurableSet).mp he] with p hp
    by_cases hd : p ∈ domain
    · filter_upwards [hp hd] with x h
      exact fun _ => h.trans (add_comm _ _)
    · exact ae_of_all _ fun _ h => (hd h).elim
  refine ⟨f,?_⟩
  filter_upwards [hx,(Measure.ae_ae_comm (p := good) hmeas).mp ha] with x h₁ h₂
  exact ⟨h₁,h₂⟩

/-- Lemma 14.2 for every compact set of interior heights. -/
theorem lemma_14_2 (hx : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hw : Measurable w)
    (h : eq_14_1 ξ w) (K : Set ℝ) (hk : IsCompact K) (hi : K ⊆ Ioo 0 1) :
    ∃ M : ℝ, ∀ᵐ z ∂ξ.prod (volume.restrict K), ‖w z‖ ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0, by simp⟩
  obtain ⟨f,hc⟩ := columns hx hw h
  let d := fun y : ℝ => min y (1-y)
  obtain ⟨a,ha,hmin⟩ := hk.exists_isMinOn hne (show Continuous d by unfold d; fun_prop).continuousOn
  have hp : 0 < d a := lt_min (hi ha).1 (sub_pos.mpr (hi ha).2)
  have hl : d a ≤ a := min_le_left _ _
  have hr : d a ≤ 1-a := min_le_right _ _
  obtain ⟨M,hM⟩ := strip_bound hw hc (show 0 < d a/3 by positivity) (by linarith)
  refine ⟨M, (Measure.ae_prod_iff_ae_ae (measurableSet_le hw.norm measurable_const)).mpr ?_⟩
  filter_upwards [hc] with x he
  apply (ae_restrict_iff' hk.measurableSet).mpr
  filter_upwards [hM x he] with y hb
  intro hy
  have hh : d a ≤ d y := hmin hy
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hh
  exact hb ⟨by linarith,by linarith⟩

/-- Proposition 14.3, with one global set of the eight coefficients in (3.2). -/
theorem proposition_14_3 (hx : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hw : Measurable w)
    (h : eq_14_1 ξ w) :
    ∃ d₁ d₂ a₁₁ a₁₂ a₂₁ a₂₂ e₁ e₂ : ℝ,
      ∀ᵐ z ∂ξ.prod (volume.restrict (Icc (0:ℝ) 1)),
        w z = projField d₁ d₂ a₁₁ a₁₂ a₂₁ a₂₂ e₁ e₂ z := by
  obtain ⟨f,hc⟩ := columns hx hw h
  obtain ⟨B,hB⟩ := global_field hw hc
  refine ⟨B 0 2,B 1 2,B 0 0-B 2 2,B 0 1,B 1 0,B 1 1-B 2 2,-B 2 0,-B 2 1,?_⟩
  filter_upwards [hB] with z hz
  rw [hz]
  change affineVelocity z (B.mulVec (hom z)) = _
  ext <;> simp [affineVelocity,projField,hom,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

end BLBC.Submission
