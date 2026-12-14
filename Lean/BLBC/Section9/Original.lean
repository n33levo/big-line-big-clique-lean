import BLBC.Section9.Model

/-!
# Endpoint tests on the original conditional law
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

lemma onData_meas {F : EndpointTest} (hf : Measurable F) : Measurable (onData F) :=
  hf.comp (measurable_fst.prodMk (compactify_cont.measurable.prodMap
    compactify_cont.measurable |>.comp measurable_snd))

omit [NullSingletonClass ξ] in
lemma unpack_ae (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1) (κ : VelocityKernel) [IsMarkovKernel κ]
    (p : Pt) : ∀ᵐ b ∂Λ ξ κ p, unpack (compactify b) = b := by
  have he : (Λ ξ κ p).map Prod.fst = ξ := Measure.fst_compProd ξ (lineKernel κ p)
  rw [← he] at hξ
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hξ] with b hb
  simp [compactify,unpack,unitCoord,clip_eq hb]

lemma original_mean (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1)
    (κ : VelocityKernel) [IsMarkovKernel κ] {F : PairTest} (hf : Measurable F) (q : Pt) :
    mean ξ κ (onData (weighted ξ F)) q = iid F q (original ξ κ (inverse ξ q)) := by
  let p := inverse ξ q
  rw [original,iid_eq hξ (project_meas _) (original_fst ξ κ _) hf]
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (unpack_ae hξ κ p),
    Measure.quasiMeasurePreserving_snd.ae (unpack_ae hξ κ p)] with z h₁ h₂
  simp only [pairDensity,onData,weighted,projected,h₁,h₂]
  rfl

lemma original_average (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1)
    (hc : (π : Measure Process).map Prod.fst = Local.centers Q) (hQ : MeasurableSet Q)
    (ha : Local.average π = target Q (pairLaw ξ κ)) {F : PairTest} (hf : Measurable F) :
    (∫⁻ ω, localMean π (weighted ξ F) ω ∂(π : Measure Process)) =
      ∫⁻ ω, iid F ω.1 (original ξ κ (inverse ξ ω.1)) ∂(π : Measure Process) := by
  have hw := weighted_meas ξ hf
  have he (d : PairData) :
      (∫⁻ z, onView (weighted ξ F) (assemble (d,z)) ∂(uniform : Measure Pt)) =
        onData (weighted ξ F) d := by
    change (∫⁻ _z, onData (weighted ξ F) d ∂(uniform : Measure Pt)) = _
    simp
  rw [localMean_integral π hw,ha,target_integral (onView_meas hw)]
  simp_rw [he]
  rw [mean_over (onData_meas hw) hQ,← hc,
    lintegral_map (mean_meas κ (onData_meas hw)) measurable_fst]
  exact lintegral_congr (fun ω => original_mean hξ κ hf ω.1)

end
end BLBC.Sweep.Layers

