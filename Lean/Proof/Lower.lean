import Paper.Shortfall
import Paper.Paid
import Paper.LocalLimit
import Proof.Separated

/-! Lemma 11.2. Use a unit integral in the second limit.
Only separated ordered intervals enter either application of Fatou. -/
namespace BLBC.Sweep.Local.AsWritten
open BLBC.Sweep.Local.Paper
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
variable {ω : Process} {φ : ℕ → ℕ}

theorem statistic_limit (hw : validLists ω) (he : clearAt π ω (rankBox p r))
    [IsFiniteMeasure (component π ω)] (ha : OnPlane ω φ (component π ω)) (hb : 0 < B) :
    Tendsto (fun k => statistic (rankBox p r) B (φ k).factorial ω) atTop
      (𝓝 ((B:ℝ)⁻¹ * (pairCount (component π ω)).real (rankBox p r) -
        (hiddenCount (component π ω)).real (rankBox p r))) := by
  have h := (Z_limit hw he ha B).const_mul (mass * B)⁻¹
  rw [exact_integral] at h
  have hu : mass⁻¹ * mass = 1 := by
    have e := Paper.normalized.2.2.2
    unfold ψ at e
    rw [integral_div,div_eq_inv_mul] at e
    exact e
  have hb' : (B:ℝ) ≠ 0 := by positivity
  have e (x y : ℝ) : (mass * B)⁻¹ * (mass * (x - B*y)) = (B:ℝ)⁻¹*x - y := by
    rw [mul_inv]
    calc
      _ = mass⁻¹ * mass * ((B:ℝ)⁻¹ * (x - B*y)) := by ring
      _ = _ := by rw [hu,one_mul,mul_sub,← mul_assoc,inv_mul_cancel₀ hb',one_mul]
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
  have h₁ := AsWritten.statistic_limit hw'.1 he' hw'.2.2 hb
  have h₂ := (max_le_iff.mp (hω _ (h₁.max (tendsto_const_nhds (x := (0:ℝ)))))).1
  exact (inv_mul_le_iff₀ (by positivity : 0 < (B:ℝ))).mp (sub_nonpos.mp h₂)


variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]

theorem lemma_11_2
    (ho : ∀ᵐ ω ∂(π : Measure Process), ∀ᵐ z ∂pairCount (component π ω), orderedEnds z)
    (hmean : (π : Measure Process).bind (componentPairs π) = gapProduct ξ (intensityScale ξ))
    (ht : ∀ h, MeasurePreserving (shift h) (π : Measure Process) (π : Measure Process)) (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ x ∈ A n, x ∈ square)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hl : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ IsFiniteMeasure (component π ω) ∧
      OnPlane ω φ (component π ω)) :
    ∀ᵐ ω ∂(π : Measure Process),
      pairCount (component π ω) ≤ (B:ℝ≥0) • hiddenCount (component π ω) := by
  have boxes (p : ℕ) (r : ℕ × ℕ) : ∀ᵐ ω ∂(π : Measure Process), 0 < p → r ∈ BLBC.Sweep.Paper.separated p →
      (pairCount (component π ω)).real (rankBox p r) ≤
        B * (hiddenCount (component π ω)).real (rankBox p r) := by
    by_cases hs' : r ∈ BLBC.Sweep.Paper.separated p
    swap
    · exact ae_of_all _ fun _ _ h => (hs' h).elim
    by_cases hp : 0 < p
    · exact (AsWritten.normalized_box hm hv hx hs hn hB hb ha hl hφ hw
        (boundaries ht (hw.mono fun _ h => h.1) hmean hp r)).mono fun _ h _ _ => h
    · exact ae_of_all _ fun _ h => (hp h).elim
  filter_upwards [hw,ho,ae_all_iff.mpr (fun p => ae_all_iff.mpr (boxes p))] with ω hω horder he
  have := hω.2.1
  let ν := component π ω
  have hs' : ∀ᵐ z ∂pairCount ν, z ∈ square ∧ z.1 < z.2 :=
    horder.mono fun _ h =>
      ⟨⟨⟨h.1.le,(h.2.1.trans h.2.2).le⟩,⟨(h.1.trans h.2.1).le,h.2.2.le⟩⟩,h.2.1⟩
  apply measure_le_tests
  intro g hg hg'
  rw [integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,NNReal.coe_natCast]
  refine compare_separated (u := id) (G := fun z _ => g z) measurable_id
    hs' (ae_mono (hidden_le ν) hs') (fun _ => measurable_const)
    (fun z _ => ⟨hg z,hg' z⟩) (fun _ => g.continuous) B ?_
  intro p hp r hr
  rw [Set.preimage_id,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (he p r hp hr) (hg _)


end
end BLBC.Sweep.Local.AsWritten
