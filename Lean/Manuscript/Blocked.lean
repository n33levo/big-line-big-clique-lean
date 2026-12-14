import Manuscript.Fatou
import BLBC.Section8.LocalFormulas
/-! §11.2. Positive-part comparison on the actual invariant components.
Use abscissa intervals to approximate continuous tests, then use measure
domination. This avoids exceptional interval boundaries. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

variable {P : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {ε : ℝ} {f : C(Ends,ℝ)}

theorem paid_limit (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ x ∈ A n, x ∈ square)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hl : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ IsFiniteMeasure (component π ω) ∧
      OnPlane ω φ (component π ω))
    (hp : 0 < p) (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ 1) (ho : oscillates f p ε) :
    ∀ᵐ ω ∂(π : Measure Process), (∫ z, allTest f z ∂component π ω) ≤
      ∫ z, paid f B ε z ∂component π ω := by
  have ht := factorial_tendsto_atTop.comp hφ.tendsto_atTop
  have h₀ : Tendsto (fun k => 2*Real.sqrt 2 / ((φ k).factorial:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  have h := ENNReal.tendsto_ofReal (h₀.const_mul (factor Q p B Δ))
  rw [mul_zero,ENNReal.ofReal_zero] at h
  let u := fun k ω => max (deficitAt (diff f B ε) (Nat.factorial_pos (φ k)) ω) 0
  have hu (k) : Measurable (u k) := (deficit_measurable _ _).max measurable_const
  have hlim := second_fatou hu h (fun k =>
    fixed_radius hm hv hx hs hn hB hb ha hl hp hf hf' ho (Nat.factorial_pos (φ k)))
  filter_upwards [hw,hlim] with ω hw' hω
  have := hw'.2.1
  have h₁ := deficit_limit hw'.1 hw'.2.2 (diff f B ε)
  have h₂ := (max_le_iff.mp (hω _ (h₁.max (tendsto_const_nhds (x := (0:ℝ)))))).1
  have h₃ := nonpos_of_mul_nonpos_right h₂ tent_mass
  have hi (g : C(Details,ℝ)) : Integrable g (component π ω) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [diff,ContinuousMap.sub_apply,integral_sub (hi _) (hi _)] at h₃
  exact sub_nonpos.mp h₃

variable [IsFiniteMeasure (average π)]

theorem lemma_11_2 (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ x ∈ A n, x ∈ square)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hl : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ IsFiniteMeasure (component π ω) ∧
      OnPlane ω φ (component π ω)) :
    ∀ᵐ ω ∂(π : Measure Process),
      pairCount (component π ω) ≤ (B:ℝ≥0) • hiddenCount (component π ω) := by
  apply simultaneous
  intro f
  have he (n : ℕ) : 0 < 1 / ((n:ℝ) + 1) := by positivity
  choose p hp ho using fun n => oscillates_exists f.val (he n)
  have h := ae_all_iff.mpr fun n =>
    paid_limit hm hv hx hs hn hB hb ha hl hφ hw (hp n)
      (fun x => (f.property x).1) (fun x => (f.property x).2) (ho n)
  filter_upwards [h,component_finite] with ω hω hi
  let ν := component π ω
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ν.real Set.univ)).const_add
    ((B:ℝ) * ∫ z, hiddenTest f.val z ∂ν)
  rw [mul_zero,add_zero] at hlim
  refine ge_of_tendsto hlim (.of_forall fun n => ?_)
  exact (hω n).trans_eq (paid_integral ν B f.val _)

end
end BLBC.Sweep.Local.Manuscript

namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000
variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {ω : Process} {Q : Set Pt} {δ : ℝ} {G : Test → Pt}
  {φ : ℕ → ℕ} {ν : Measure Details} [IsFiniteMeasure ν] {L B : ℕ}


variable {m : ProbabilityMeasure Pt} {π : ProbabilityMeasure Process}
  [IsFiniteMeasure (average π)] {ξ : Measure ℝ} {t Δ : ℕ} {ψ : ℕ → ℕ}

theorem component_columns (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ x ∈ A n, x ∈ square)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hd : 0 < δ) (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ Second.polygon (A n))
    (hξ : ∀ᵐ y ∂ξ, y ∈ Set.Icc (0:ℝ) 1) (hψ : StrictMono ψ)
    (hl : Tendsto (fun n => law m (A (ψ n)) (D (ψ n)) (v (ψ n))) atTop (𝓝 π))
    (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ properMarks ξ ω ∧ Realized Q A D v ω) :
    ∃ (G : Test → Process → Pt) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ i, Measurable (G i)) ∧
      ∀ᵐ ω ∂(π : Measure Process),
        let P := pairCount (component π ω)
        IsFiniteMeasure (component π ω) ∧ OnPlane ω φ (component π ω) ∧
        OnCompacts ω φ (fun i => G i ω) ∧ (∀ᵐ p ∂P, orderedEnds p) ∧
        (∀ i, G i ω = vectorIntegral (derivative P) (test i)) ∧
        (∀ i j, bracket P (test i) (test j) = det2 (G i ω) (G j ω)) ∧
        (∀ b, G (axis b) ω = if b then (0,1) else (1,0)) ∧
        (∫ p, p.2 - p.1 ∂P) = 1 ∧ Rectangles P ∧
        NullSingletonClass (rho P) ∧ (∀ᵐ x ∂rho P, Typical P x) ∧
        ∃ x z y, ColumnRanks P x z y := by
  have hw' := hw.mono fun _ h => And.intro h.1 h.2.1
  have ha' := hw.mono fun _ h => And.intro h.1 h.2.2
  obtain ⟨G,φ,hφ,hG,hc⟩ := spatial_averaging ht hw'
  have hh := lemma_11_2 (A := A ∘ ψ) (D := D ∘ ψ) (v := v ∘ ψ)
    hm hv (fun _ => hx _) (fun _ => hs _) (hn.comp hψ.tendsto_atTop)
    hB hb (fun _ => ha _) hl hφ (by
      filter_upwards [hw,hc] with ω hw hc
      exact ⟨hw.1,hc.1,hc.2.2.1⟩)
  have hL : ∀ n, LineBound (A n) L := fun n => (ha n).1
  refine ⟨G,φ,hφ,hG,?_⟩
  filter_upwards [hc,hh,ha',pairCount_order hξ hw',side_limit hs hL ha'] with ω hc' hh' hr hp hadj
  obtain ⟨hf,_,hplane,hcomp⟩ := hc'
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_,_,_,h₆,_,h₇,h₈⟩ :=
    local_formulas hx hs hL hn hd hin hr.1 hr.2 hφ hcomp hplane hp hh' hadj
  exact ⟨hf,hplane,hcomp,hp,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

end
end BLBC.Sweep.Local.Manuscript
