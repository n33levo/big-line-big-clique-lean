import Manuscript.Statements

/-! Proposition 12.1, Lemma 14.1 and the last paragraph as written.
The coefficients in the input of Lemma 14.1 need no measurable choice.
Two independent samples recover the measurable coefficients. -/
namespace BLBC.Manuscript
open MeasureTheory ProbabilityTheory Filter Topology Set Classical Matrix
open Sweep Sweep.Second Sweep.Layers Sweep.Fields
noncomputable section
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 2800
variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ]

def Eq121 (ξ : Measure ℝ) (κ : VelocityKernel) : Prop :=
  ∀ᵐ p ∂(volume.restrict domain), ∃ α β : ℝ, ∀ᵐ z ∂Λ ξ κ p,
    z.2.2 - p.2 * z.2.1 = α + β*z.1

omit [NullSingletonClass ξ] in
lemma to_eq121 {f : Pt → Pt} (hf : AffineLaw ξ κ f) : Eq121 ξ κ := by
  apply (ae_restrict_iff' domain_open.measurableSet).mpr
  filter_upwards [hf] with p hp hd
  refine ⟨(f p).2,(f p).1,?_⟩
  refine (Measure.ae_compProd_iff (κ := lineKernel κ p)
    (p := fun z => z.2.2 - p.2*z.2.1 = (f p).2 + (f p).1*z.1)
    (measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr ?_
  filter_upwards [hp hd] with x hx
  filter_upwards [hx] with w hw
  exact hw.trans (add_comm _ _)

theorem proposition_12_1 {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedNonrigid L t Δ) :
    ∃ (ξ : Measure ℝ) (κ : VelocityKernel),
      IsProbabilityMeasure ξ ∧ NullSingletonClass ξ ∧ (∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) ∧
      IsMarkovKernel κ ∧ Eq121 ξ κ ∧
      ∀ M, ¬ (∀ᵐ z ∂(ξ.prod unitVolume) ⊗ₘ κ, z.2 = asField M z.1) := by
  obtain ⟨ξ,κ,f,hξ,hd,hx,hκ,_,ha,he⟩ :=
    Matched.BLBC.Sweep.Layers.submitted_proposition_9_1 hp hu
  exact ⟨ξ,κ,hξ,hd,hx,hκ,to_eq121 ha,he⟩

lemma measurable_fit (he : Eq121 ξ κ) : AffineLaw ξ κ (coefficients ξ κ) := by
  filter_upwards [(ae_restrict_iff' domain_open.measurableSet).mp he] with p hp hd
  obtain ⟨α,β,h⟩ := hp hd
  let a := (β,α)
  have hm : original ξ κ p = model ξ a := by
    calc
      _ = (Λ ξ κ p).map (graphOf a ∘ Prod.fst) := by
        apply Measure.map_congr
        filter_upwards [h] with z hz
        exact Prod.ext rfl (hz.trans (add_comm _ _))
      _ = _ := by
        rw [← Measure.map_map (graphOf_meas a) measurable_fst,model]
        have hf : (Λ ξ κ p).map Prod.fst = ξ := Measure.fst_compProd _ _
        rw [hf]
  have hfit := fits_of_model hm
  have h' := ae_of_ae_map (project_meas p).aemeasurable hfit
  exact Measure.ae_ae_of_ae_compProd (μ := ξ) (κ := lineKernel κ p) h'

lemma dirac_of_constant {m : Measure Pt} [IsProbabilityMeasure m] {p : Pt}
    (h : ∀ᵐ z ∂m, z = p) : m = Measure.dirac p := by
  have he : m.map id = m.map (fun _ => p) := Measure.map_congr h
  simpa using he

theorem lemma_14_1 (hx : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (he : Eq121 ξ κ) :
    ∃ w : Pt → Pt, Measurable w ∧
      (∀ᵐ z ∂ξ.prod (volume.restrict (Ioo (0:ℝ) 1)), κ z = Measure.dirac (w z)) ∧
      (∀ᵐ z ∂(ξ.prod unitVolume) ⊗ₘ κ, z.2 = w z.1) ∧
      Submission.eq_14_1 ξ w := by
  let f := coefficients ξ κ
  have hf := coefficients_meas ξ κ
  obtain ⟨hw,hc⟩ := deterministic hx hf (measurable_fit he)
  refine ⟨velocity κ,velocity_meas κ,?_,hw,fun p => (f p).2,fun p => (f p).1,?_,?_,?_⟩
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [Measure.ae_ae_of_ae_compProd hw] with z hz
    exact dirac_of_constant hz
  · exact hf.snd
  · exact hf.fst
  · have h := simultaneous_slices_for_field hf (velocity_meas κ) hc
    apply (ae_restrict_iff' domain_open.measurableSet).mpr
    filter_upwards [h] with p hp hd
    filter_upwards [hp] with x hx'
    exact (hx' hd).trans (add_comm _ _)
where
  simultaneous_slices_for_field {g w : Pt → Pt} (hg : Measurable g) (hw : Measurable w)
      (hc : ∀ᵐ x ∂ξ, Column g w x) :
      ∀ᵐ p ∂(volume : Measure Pt), ∀ᵐ x ∂ξ, p ∈ domain →
        transverse p.2 (w (x,line p x)) = lineHeight (g p) x := by
    let ok := fun (p : Pt) (x : ℝ) => p ∈ domain →
      transverse p.2 (w (x,line p x)) = lineHeight (g p) x
    have hm : MeasurableSet {z : Pt × ℝ | ok z.1 z.2} := by
      have hu : MeasurableSet {z : Pt × ℝ |
          transverse z.1.2 (w (z.2,line z.1 z.2)) = lineHeight (g z.1) z.2} := by
        simp only [transverse,line,lineHeight]
        apply measurableSet_eq_fun <;> fun_prop
      simp only [ok,imp_iff_not_or,Set.ofPred_or]
      exact (measurable_fst domain_open.measurableSet).compl.union hu
    exact (Measure.ae_ae_comm (p := ok) hm).mpr (hc.mono fun _ h => h.2)

theorem final_contradiction {t L Δ : ℕ} (hp : Pred t) (hu : UnboundedNonrigid L t Δ) : False := by
  obtain ⟨ξ,κ,hξ,hd,hx,hκ,he,hno⟩ := proposition_12_1 hp hu
  obtain ⟨w,hw,_,h,heq⟩ := lemma_14_1 hx he
  obtain ⟨u,v,a,b,c,d,r,s,hF⟩ := Matched.BLBC.Submission.proposition_14_3 hx hw heq
  let M : Mat := !![a,b,u; c,d,v; -r,-s,0]
  apply hno M
  have hfst : ((ξ.prod unitVolume) ⊗ₘ κ).map Prod.fst = ξ.prod unitVolume :=
    Measure.fst_compProd _ _
  change ∀ᵐ z ∂ξ.prod unitVolume, w z = _ at hF
  rw [← hfst] at hF
  filter_upwards [h,ae_of_ae_map measurable_fst.aemeasurable hF] with z hz hfield
  rw [hz,hfield]
  change projField _ _ _ _ _ _ _ _ z.1 = affineVelocity z.1 (M *ᵥ hom z.1)
  ext <;> simp [M,affineVelocity,projField,hom,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem theorem_1_1 : MainTheorem :=
  mainTheorem_of_remaining (fun t L Δ _ _ _ => Matched.BLBC.submitted_lemma_3_3 t L Δ)
    (fun _ _ _ _ _ hp hn => final_contradiction hp hn)

theorem page_1 : Printed.Theorem11 := Submission.page_one_of_main theorem_1_1
theorem corollary_1_2 : BigLineBigCliqueConjecture := conjecture_of_mainTheorem theorem_1_1

theorem finite_N : Printed.Corollary12 := by
  intro ℓ k hℓ hk
  obtain ⟨n,hn⟩ := corollary_1_2 ℓ k hℓ hk
  have hu : Printed.N ℓ k ≤ n := sInf_le ⟨n,hn,rfl⟩
  exact hu.trans_lt (ENat.natCast_lt_top _)

theorem green_70 : Green70Statement := conjecture_iff_green70.mp corollary_1_2

end
end BLBC.Manuscript
