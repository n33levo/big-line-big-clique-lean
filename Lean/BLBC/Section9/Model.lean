import BLBC.Section9.Projection

/-!
# Endpoint tests on a component supported on an affine graph
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

open ProbabilityTheory

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {Q : Set Pt} {π : ProbabilityMeasure Process}

def iid (F : PairTest) (q : Pt) (m : Measure Pt) := ∫⁻ z, F (q,z) ∂m.prod m

lemma iid_eq (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1) {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {g : X → Pt} (hg : Measurable g)
    (he : (μ.map g).fst = ξ) {F : PairTest} (hf : Measurable F) (q : Pt) :
    iid F q (μ.map g) = ∫⁻ x, Second.jac ξ ((g x.1).1,(g x.2).1) *
      twoTerms ξ (fun b => F (q,b)) (g x.1,g x.2) ∂μ.prod μ := by
  have : IsProbabilityMeasure (μ.map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have h : Measurable (fun b => F (q,b)) := hf.comp measurable_prodMk_left
  unfold iid
  rw [← recover_product hξ he h,Measure.map_prod_map _ _ hg hg,
    lintegral_map (f := fun z => Second.jac ξ (z.1.1,z.2.1) * twoTerms ξ (fun b => F (q,b)) z)
      (((jac_meas ξ).comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
        (twoTerms_meas ξ h)) (hg.prodMap hg)]
  rfl

def Matches (ξ : Measure ℝ) (π : ProbabilityMeasure Process) (ω : Process) (a : Pt) :=
  ∀ᵐ d ∂component π ω, Follows ξ ω a d.1 ∧ Follows ξ ω a d.2.1

lemma graph_mean (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1) {ω : Process} {a : Pt}
    (hc : ∀ᵐ w ∂environment π ω, ω.1 = w.1)
    (hp : pairCount (component π ω) = gapProduct ξ (intensityScale ξ))
    (hm : Matches ξ π ω a) {F : PairTest} (hf : Measurable F) :
    localMean π (weighted ξ F) ω = iid F ω.1 (model ξ a) := by
  let G := fun x : Pt => twoTerms ξ (fun z => F (ω.1,z)) (graphOf a x.1,graphOf a x.2)
  have hG : Measurable G := (twoTerms_meas ξ (hf.comp measurable_prodMk_left)).comp
    ((graphOf_meas a).prodMap (graphOf_meas a))
  rw [localMean_eq hc (weighted_meas ξ hf)]
  trans ∫⁻ x, G x ∂pairCount (component π ω)
  · rw [pairCount,lintegral_map hG pairAbscissas_cont.measurable]
    apply lintegral_congr_ae
    filter_upwards [hm] with d hd
    have e : projected ξ (ω.1,d.1,d.2.1) =
        (graphOf a (pairAbscissas d).1,graphOf a (pairAbscissas d).2) :=
      Prod.ext (Prod.ext rfl hd.1) (Prod.ext rfl hd.2)
    exact congrArg (twoTerms ξ (fun z => F (ω.1,z))) e
  rw [hp,gapProduct,lintegral_withDensity_eq_lintegral_mul _ positiveGap_meas hG,
    lintegral_smul_measure,smul_eq_mul,← lintegral_const_mul _ (positiveGap_meas.mul hG),
    model,iid_eq hξ (graphOf_meas a) (model_fst ξ a) hf]
  apply lintegral_congr
  intro x
  change _ = Second.jac ξ x * G x
  rw [Second.jac,div_eq_mul_inv,mul_comm (x.2-x.1),
    ENNReal.ofReal_mul (inv_nonneg.mpr (det_pos hξ).le),mul_assoc]
  rfl

end
end BLBC.Sweep.Layers

