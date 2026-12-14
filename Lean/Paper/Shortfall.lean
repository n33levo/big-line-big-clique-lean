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

theorem statistic_limit (hw : validLists ω) (he : clearAt π ω (rankBox p r))
    [IsFiniteMeasure (component π ω)] (ha : OnPlane ω φ (component π ω)) (hb : 0 < B) :
    Tendsto (fun k => statistic (rankBox p r) B (φ k).factorial ω) atTop
      (𝓝 ((B:ℝ)⁻¹ * (pairCount (component π ω)).real (rankBox p r) -
        (hiddenCount (component π ω)).real (rankBox p r))) := by
  have h := (Z_limit hw he ha B).const_mul (mass * B)⁻¹
  rw [exact_integral] at h
  have hm := mass_pos.ne'
  have hb' : (B:ℝ) ≠ 0 := by positivity
  have e (x y : ℝ) : (mass * B)⁻¹ * (mass * (x - B*y)) = (B:ℝ)⁻¹*x - y := by
    field_simp
  rw [show (∫ x, tent x) = mass from rfl,e] at h
  exact h.congr' (.of_forall fun k => (statistic_eq hw he _ (Nat.factorial_pos (φ k))).symm)

theorem normalized_box (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ x ∈ A n, x ∈ square)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hl : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ IsFiniteMeasure (component π ω) ∧
      OnPlane ω φ (component π ω))
    (he : ∀ᵐ ω ∂(π : Measure Process), clearAt π ω (rankBox p r)) :
    ∀ᵐ ω ∂(π : Measure Process),
      (pairCount (component π ω)).real (rankBox p r) ≤
        B * (hiddenCount (component π ω)).real (rankBox p r) := by
  have ht := factorial_tendsto_atTop.comp hφ.tendsto_atTop
  have h₀ : Tendsto (fun k => 2*Real.sqrt 2 / ((φ k).factorial:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  have h := ENNReal.tendsto_ofReal ((h₀.const_mul (Manuscript.factor Q 0 B Δ)).const_mul
    (mass * B)⁻¹)
  rw [mul_zero,mul_zero,ENNReal.ofReal_zero] at h
  let u := fun k ω => max (statistic (rankBox p r) B (φ k).factorial ω) 0
  have hu (k) : Measurable (u k) := (statistic_meas (rect_meas p r) _ _).max measurable_const
  have hlim := second_fatou hu h (fun k =>
    radius_cost hm hv hx hs hn hB hb ha hl (Nat.factorial_pos _) ((hw.mono fun _ h => h.1).and he))
  filter_upwards [hw,he,hlim] with ω hw' he' hω
  have := hw'.2.1
  have h₁ := statistic_limit hw'.1 he' hw'.2.2 hb
  have h₂ := (max_le_iff.mp (hω _ (h₁.max (tendsto_const_nhds (x := (0:ℝ)))))).1
  exact (inv_mul_le_iff₀ (by positivity : 0 < (B:ℝ))).mp (sub_nonpos.mp h₂)

end
end BLBC.Sweep.Local.Paper
