import Paper.Positive
import BLBC.Section8.Lemma83

/-! The boundaries in Lemma 11.2 are null both in the actual process
and in its conditional intensity. Use the first moment, before any
identification of the conditional law. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset BLBC.Sweep.Local.Manuscript
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1500000
variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}
  {P J : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {r : ℕ × ℕ}
open BLBC.Sweep.Manuscript.First
open BLBC.Sweep.Paper
open BLBC.Sweep.Paper renaming rect → rankBox
variable {f g : C(Ends,ℝ)}


def clearAt (π : ProbabilityMeasure Process) (ω : Process) (S : Set Pt) :=
  (∀ᵐ z ∂component π ω, pairAbscissas z ∉ frontier S) ∧
  ∀ R, ∀ᵐ z ∂scaled ω R, pairAbscissas z.2 ∉ frontier S

lemma boundaries {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (ht : ∀ h, MeasurePreserving (shift h) (π : Measure Process) (π : Measure Process))
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω)
    (hmean : (π : Measure Process).bind (componentPairs π) = gapProduct ξ (intensityScale ξ))
    (hp : 0 < p) (r) : ∀ᵐ ω ∂(π : Measure Process), clearAt π ω (rankBox p r) := by
  let S := rankBox p r
  have hb : ∀ᵐ z ∂(π : Measure Process).bind (componentPairs π), z ∉ frontier S := by
    rw [hmean,gapProduct]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact (BLBC.Sweep.Paper.avoids (μ := ξ) hp r).filter_mono (Measure.ae_smul_measure_le _)
  have hc := Measure.ae_ae_of_ae_bind (componentPairs_meas π).aemeasurable hb
  rw [componentPairs_mean] at hb
  have ha : ∀ᵐ z ∂average π, abscissasOf z ∉ frontier S :=
    ae_of_ae_map abscissasOf_meas.aemeasurable hb
  have h₀ := average_full (S := abscissasOf ⁻¹' (frontier S)ᶜ)
    (abscissasOf_meas isClosed_frontier.measurableSet.compl) ha
  have hh := ae_all_iff.mpr fun h => (ht h).quasiMeasurePreserving.ae h₀
  filter_upwards [hc,hh,hw] with ω hc hh hw
  refine ⟨ae_of_ae_map pairAbscissas_cont.measurable.aemeasurable hc,fun R => ?_⟩
  apply Filter.Eventually.filter_mono (Measure.ae_smul_measure_le _)
  apply (ae_map_iff (shrink_cont R).measurable.aemeasurable
    ((pairAbscissas_cont.measurable.comp measurable_snd) isClosed_frontier.measurableSet.compl)).mpr
  apply Measure.ae_sum_iff.mpr
  intro h
  apply Measure.ae_sum_iff.mpr
  intro k
  by_cases hk : ω ∈ occupied h k
  · have he := hh h
    rw [size_shift] at he
    have e := he k ((hw h k).mp hk)
    rw [view_shift] at e
    rw [contribution,ite_eq_left hk,ae_dirac_eq]
    exact e
  · simp [contribution,hk]

end
end BLBC.Sweep.Local.Paper
