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


lemma costs {r : ℕ × ℕ} (hr : 0 < R)
    (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ x ∈ A n, x ∈ square)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hl : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π))
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ clearAt π ω (rankBox p r)) :
    value (π : Measure Process) (fun ω => max (Z (rankBox p r) B hr ω) 0) ≤
      ENNReal.ofReal (Manuscript.factor Q 0 B Δ * (2 * Real.sqrt 2 / R)) := by
  let S := rankBox p r
  let u := fun j ω => ENNReal.ofReal (max (deficitAt (low S B j) hr ω) 0)
  have hu (j) : Measurable (u j) :=
    ((deficit_measurable _ _).max measurable_const).ennreal_ofReal
  have he : value (π : Measure Process) (fun ω => max (Z S B hr ω) 0) =
      ∫⁻ ω, liminf (fun j => u j ω) atTop ∂(π : Measure Process) := by
    apply lintegral_congr_ae
    filter_upwards [hw] with ω hh
    exact (ENNReal.tendsto_ofReal ((to_Z hh.1 hh.2 B hr).max
      (tendsto_const_nhds (x := (0:ℝ))))).liminf_eq.symm
  rw [he]
  refine (lintegral_liminf_le hu).trans ((liminf_le_liminf ?_).trans (liminf_const _).le)
  filter_upwards with j
  exact Paper.fixed_radius hm hv hx hs hn hB hb ha hl
    (f := lower S j) (g := upper S j) (p := p) (r := r) (approx S j) hr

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

theorem one_box (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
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
  have h := ENNReal.tendsto_ofReal (h₀.const_mul (Manuscript.factor Q 0 B Δ))
  rw [mul_zero,ENNReal.ofReal_zero] at h
  let u := fun k ω => max (Z (rankBox p r) B (Nat.factorial_pos (φ k)) ω) 0
  have hu (k) : Measurable (u k) := (Z_meas _ _ _).max measurable_const
  have hlim := second_fatou hu h (fun k =>
    costs (Nat.factorial_pos _) hm hv hx hs hn hB hb ha hl ((hw.mono fun _ h => h.1).and he))
  filter_upwards [hw,he,hlim] with ω hw' he' hω
  have := hw'.2.1
  have h₁ := Z_limit hw'.1 he' hw'.2.2 B
  have h₂ := (max_le_iff.mp (hω _ (h₁.max (tendsto_const_nhds (x := (0:ℝ)))))).1
  have h₃ := nonpos_of_mul_nonpos_right h₂ tent_mass
  rwa [exact_integral,sub_nonpos] at h₃

end
end BLBC.Sweep.Local.Paper
