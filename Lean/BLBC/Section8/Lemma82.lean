import BLBC.Section8.Scores

/-!
# Lemma 8.2, the componentwise hidden-pair lower bound

The constants are those of the predecessor bound. All comparisons
are for the actual disintegration of the stationary law.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {L t Δ B : ℕ} {Q : Set Pt} {m : ProbabilityMeasure Pt} {π : ProbabilityMeasure Process}
  [IsFiniteMeasure (average π)]

theorem lemma_8_2 (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ x ∈ A n, x ∈ square)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hl : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π))
    (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω) :
    ∀ᵐ ω ∂(π : Measure Process),
      pairCount (component π ω) ≤ (B:ℝ≥0) • hiddenCount (component π ω) := by
  apply simultaneous
  intro f
  have he (n : ℕ) : 0 < 1 / ((n:ℝ) + 1) := by positivity
  choose p hp ho using fun n => oscillates_exists f.val (he n)
  have h := ae_all_iff.mpr fun n =>
    paid_limit hm hv hx hs hn hB hb ha hl ht hw (hp n) (he n).le
      (fun x => (f.property x).1) (fun x => (f.property x).2) (ho n)
  filter_upwards [h,component_finite] with ω hω hi
  let ν := component π ω
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ν.real Set.univ)).const_add
    ((B:ℝ) * ∫ z, hiddenTest f.val z ∂ν)
  rw [mul_zero,add_zero] at hlim
  refine ge_of_tendsto hlim (.of_forall fun n => ?_)
  exact (hω n).trans_eq (paid_integral ν B f.val _)

end
end BLBC.Sweep.Local

