import Paper.FiniteCost
import Paper.BoxLimit

/-! Page 22. Apply Fatou at fixed R to the actual indicator, and again
as R tends to infinity. Both use the same normalized statistic. -/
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
variable {S : Set Pt} {ω : Process} {φ : ℕ → ℕ}

lemma radius_cost (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ x ∈ A n, x ∈ square)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hl : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π))
    (hr : 0 < R)
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ clearAt π ω (rankBox p r)) :
    value (π : Measure Process) (fun ω => max (statistic (rankBox p r) B R ω) 0) ≤
      ENNReal.ofReal ((mass * B)⁻¹ * (Manuscript.factor Q 0 B Δ * (2 * Real.sqrt 2 / R))) := by
  have ha' : Tendsto (fun n => 1/((A n).card:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have h := ENNReal.tendsto_ofReal (((ha'.add_const (2 * Real.sqrt 2 / R)).const_mul
    (Manuscript.factor Q 0 B Δ)).const_mul (mass * B)⁻¹)
  rw [zero_add] at h
  refine first_fatou hl ((statistic_meas (rect_meas p r) B R).max measurable_const)
    (fun _ => le_max_right _ _) (hw.mono fun _ hω =>
      (statistic_cont hb R hω.1 hω.2).max continuousAt_const) h ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n h
  exact finite_cost hm hv (hx n) (hs n) hB hb (ha n) h hr (v n) p r


end
end BLBC.Sweep.Local.Paper
