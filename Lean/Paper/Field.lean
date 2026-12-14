import Paper.Coefficients
import Submission.Field

/-! Pass from the L² slope equations to a single field on the exhaustions.
Measurable coefficients are retained when interchanging the quantifiers. -/
namespace BLBC.Sweep.Fields.Paper
open Classical MeasureTheory Filter Topology Set Metric Second Manuscript
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 3200
open Layers ProbabilityTheory
variable {ξ : Measure ℝ} {f w : Pt → Pt}

theorem field_on_inner [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hf : Measurable f) (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) (k : ℕ) :
    ∃ M, ∀ᵐ x ∂ξ, ∀ᵐ y ∂(volume : Measure ℝ), y ∈ inner k → w (x,y) = asField M (x,y) := by
  choose A hA using Paper.smoothed_projective hf hw hc
  have he := ae_all_iff.mpr hA
  obtain ⟨M,hM⟩ := Manuscript.strip_bound hw hc (radius_pos k) (by linarith [radius_small k])
  let μ := ξ.prod (volume.restrict (inner k))
  have sub : (volume.restrict (inner k) : Measure ℝ) ≤ unitVolume :=
    Measure.restrict_mono (fun _ h => inner_unit h) le_rfl
  let : IsFiniteMeasure (volume.restrict (inner k) : Measure ℝ) :=
    ⟨(sub univ).trans_lt (measure_lt_top _ _)⟩
  have hμ : ∀ᵐ z ∂μ, z ∈ square := by
    apply (Measure.ae_prod_iff_ae_ae square_compact.measurableSet).mpr
    filter_upwards [hc] with x hx
    filter_upwards [ae_restrict_mem (μ := volume) (s := inner k) measurableSet_Ioo] with y hy
    exact ⟨hx.1,inner_unit hy⟩
  have hb : ∀ᵐ z ∂μ, ‖w z‖ ≤ max M 0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hw.norm measurable_const)).mpr
    filter_upwards [hc] with x hx
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hM x hx] with y hy h
    exact (hy (inner_sub h)).trans (le_max_left _ _)
  let B := fun n => A (n+k)
  have ha (n : ℕ) : ∀ᵐ z ∂μ, ‖asField (B n) z‖ ≤ max M 0 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_le (field_cont (B n)).measurable.norm measurable_const)).mpr
    filter_upwards [Manuscript.ready_ae hw hc,he] with x hx hex
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards with y hy
    dsimp only [B]
    rw [← hex _ _ (inner_increasing (Nat.le_add_left k n) hy)]
    exact smooth_bound ((hM x hx.1).mono (le_max_left M 0)) hy (Nat.le_add_left k n)
  have ht : ∀ᵐ z ∂μ, Tendsto (fun n => asField (B n) z - w z) atTop (𝓝 0) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto (𝓝 (0:Pt))
      (f := fun n z => asField (B n) z - w z)
      (fun n => (field_cont (B n)).measurable.sub hw))).mpr
    filter_upwards [Manuscript.ready_ae hw hc,he] with x hx hex
    filter_upwards [ae_mono sub hx.converges,ae_restrict_mem (μ := volume) (s := inner k)
      measurableSet_Ioo] with y hy h
    have hh := (hy.comp (tendsto_add_atTop_nat k)).sub_const (w (x,y))
    rw [sub_self] at hh
    apply hh.congr'
    exact Eventually.of_forall fun n => congrArg (· - w (x,y))
      (hex _ y (inner_increasing (Nat.le_add_left k n) h))
  obtain ⟨N,hN⟩ := closed_L2 μ hμ hw B _ ha hb ht
  refine ⟨N,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hN] with x hx
  exact (ae_restrict_iff' measurableSet_Ioo).mp hx

theorem global_field [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hf : Measurable f) (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) :
    ∃ M, ∀ᵐ z ∂ξ.prod unitVolume, w z = asField M z := by
  choose A hA using Paper.field_on_inner hf hw hc
  have he (k : ℕ) : asField (A k) = asField (A 0) := by
    apply unique_fields (ξ := ξ)
    filter_upwards [hA k,hA 0] with x hk h₀
    filter_upwards [hk,h₀] with y hy h₀' h
    exact (hy (inner_increasing (Nat.zero_le k) h)).symm.trans (h₀' h)
  refine ⟨A 0,(Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun hw (field_cont (A 0)).measurable)).mpr ?_⟩
  filter_upwards [ae_all_iff.mpr hA] with x hx
  rw [unitVolume,← Measure.restrict_congr_set Ioo_ae_eq_Icc,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_all_iff.mpr hx] with y hy h
  obtain ⟨k,hk⟩ := (eventually_inner h).exists
  exact (hy k hk).trans (congrFun (he k) (x,y))


end
end BLBC.Sweep.Fields.Paper

namespace BLBC.Paper
open MeasureTheory Set Sweep Sweep.Second Sweep.Fields Submission

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {w : Pt → Pt}

omit [NullSingletonClass ξ] in
private theorem columns (hx : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hw : Measurable w)
    (h : eq_14_1 ξ w) : ∃ f, Measurable f ∧ ∀ᵐ x ∂ξ, Column f w x := by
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
  refine ⟨f,hβ.prodMk hα,?_⟩
  filter_upwards [hx,(Measure.ae_ae_comm (p := good) hmeas).mp ha] with x h₁ h₂
  exact ⟨h₁,h₂⟩

/-- Proposition 14.3, with one global set of the eight coefficients in (3.2). -/
theorem proposition_14_3 (hx : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hw : Measurable w)
    (h : eq_14_1 ξ w) :
    ∃ d₁ d₂ a₁₁ a₁₂ a₂₁ a₂₂ e₁ e₂ : ℝ,
      ∀ᵐ z ∂ξ.prod (volume.restrict (Icc (0:ℝ) 1)),
        w z = projField d₁ d₂ a₁₁ a₁₂ a₂₁ a₂₂ e₁ e₂ z := by
  obtain ⟨f,hf,hc⟩ := columns hx hw h
  obtain ⟨B,hB⟩ := Sweep.Fields.Paper.global_field hf hw hc
  refine ⟨B 0 2,B 1 2,B 0 0-B 2 2,B 0 1,B 1 0,B 1 1-B 2 2,-B 2 0,-B 2 1,?_⟩
  filter_upwards [hB] with z hz
  rw [hz]
  change affineVelocity z (B.mulVec (hom z)) = _
  ext <;> simp [affineVelocity,projField,hom,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

end BLBC.Paper
