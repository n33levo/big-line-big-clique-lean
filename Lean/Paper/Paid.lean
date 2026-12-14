import Paper.Indicator

/-! Fatou's lemma at fixed radius, then on the spatial averaging sequence.
For the nominal coefficient B⁻¹ and a unit-mass test, divide each Z by
the positive factor B times the tent integral. -/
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


lemma exact_integral {ν : Measure Details} [IsFiniteMeasure ν] (B p r) :
    (∫ z, exactTest (rankBox p r) B z ∂ν) =
      (pairCount ν).real (rankBox p r) - B * (hiddenCount ν).real (rankBox p r) := by
  let S := rankBox p r
  let A := pairAbscissas ⁻¹' S
  have hA : MeasurableSet A := pairAbscissas_cont.measurable (rect_meas p r)
  let F := A.indicator (fun _ => (1:ℝ))
  have hu : Integrable F ν := (integrable_const _).indicator hA
  have he : exactTest S B = fun z => F z - B * markedHidden.indicator F z := by
    funext z
    simp only [exactTest,F,ind,A,markedHidden,Set.indicator,Set.mem_ofPred_eq,Set.mem_preimage,
      pairAbscissas]
  rw [he,integral_sub hu ((hu.indicator markedHidden_meas).const_mul _),
    integral_const_mul,integral_indicator markedHidden_meas]
  unfold F
  rw [integral_indicator hA,integral_indicator hA,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one]
  simp only [pairCount,hiddenCount,Measure.real,Measure.map_apply pairAbscissas_cont.measurable
    (rect_meas p r)]
  rfl


end
end BLBC.Sweep.Local.Paper
