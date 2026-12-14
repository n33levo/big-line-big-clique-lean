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


end
end BLBC.Sweep.Layers
