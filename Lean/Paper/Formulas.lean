import Paper.LocalMoment
import Paper.Atoms

/-! The second limit of the linear terms and the gradient and
Jacobian equations together. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 800000
variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {ω : Process} {Q : Set Pt} {δ : ℝ} {G : Test → Pt}
  {φ : ℕ → ℕ} {ν : Measure Details} [IsFiniteMeasure ν] {L B : ℕ}
variable {P : Finset Pt} {R : ℕ} {q : Pt}

theorem local_moment (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hl : ∀ n, LineBound (A n) L)
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hd : 0 < δ)
    (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ Second.polygon (A n))
    (hw : validLists ω) (hr : Realized Q A D v ω) (hφ : StrictMono φ)
    (hc : OnCompacts ω φ G) (ha : OnPlane ω φ ν) (i : Test) :
    BLBC.Sweep.moment (pairCount ν) (test i) = G i := by
  have ht := factorial_tendsto_atTop.comp hφ.tendsto_atTop
  have h₀ : Tendsto (fun k => (L:ℝ) / ((φ k).factorial:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  have proj (b : Bool) :
      bracket (pairCount ν) (test (fstTest i b)) (test (sndTest i b)) =
        if b then (G i).1 else (G i).2 := by
    have he := ((h₀.const_mul (Smooth.K:ℝ)).mul_const (factor (fstTest i b) (sndTest i b))).mul (stat_limit ha 3 1)
    rw [mul_zero,zero_mul,zero_mul] at he
    have hm := Smooth.stat_limit ha (wedgeMark (fstTest i b) (sndTest i b))
    rw [wedgeMark_integral] at hm
    have hgrad : Tendsto (fun k => tested i b (φ k).factorial ω) atTop
        (𝓝 ((∫ x, Smooth.bump x) * (if b then (G i).1 else (G i).2))) := by
      have h := Jacobian.Paper.distributional b
        (fun k => blow_lip i ω (φ k).factorial) (hc.lip i) (hc i)
        Smooth.lip Smooth.compact
      simpa only [tested,Jacobian.Paper.coord,eval_partials,integral_mul_const] using h
    have hu : dist ((∫ x, Smooth.bump x) * (if b then (G i).1 else (G i).2))
        ((∫ x, Smooth.bump x) * bracket (pairCount ν) (test (fstTest i b)) (test (sndTest i b))) ≤ 0 := by
      refine le_of_tendsto_of_tendsto (hgrad.dist hm) he ?_
      filter_upwards [ht.eventually (eventually_ge_atTop L)] with k hk
      exact gradient_error hx hs hl hn hd hin hw hr (Nat.factorial_pos _) hk i b
    exact (mul_left_cancel₀ Smooth.positive.ne' (dist_eq_zero.mp (le_antisymm hu dist_nonneg))).symm
  exact Prod.ext (proj true) (proj false)

theorem local_formulas (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hl : ∀ n, LineBound (A n) L)
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hd : 0 < δ)
    (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ Second.polygon (A n))
    (hw : validLists ω) (hr : Realized Q A D v ω) (hφ : StrictMono φ)
    (hc : OnCompacts ω φ G) (ha : OnPlane ω φ ν) (hp : ∀ᵐ p ∂pairCount ν, orderedEnds p)
    (hh : pairCount ν ≤ (B:ℝ≥0) • hiddenCount ν)
    (hadj : ∀ b, (tripleCount ν).map (branch b) ≤ (L:ℝ≥0) • pairCount ν) :
    let P := pairCount ν
    (∀ i, G i = vectorIntegral (derivative P) (test i)) ∧
      (∀ i j, bracket P (test i) (test j) = det2 (G i) (G j)) ∧
      (∀ b, G (axis b) = if b then (0,1) else (1,0)) ∧
      (∫ p, p.2 - p.1 ∂P) = 1 ∧ Rectangles P ∧
      (exterior (derivative P)).restrict {p | p.1 < p.2} = P.toSignedMeasure ∧
      NullSingletonClass P.fst ∧ NullSingletonClass P.snd ∧
      NullSingletonClass (rho P) ∧ NoAtoms (rho P) ∧
      (∀ᵐ x ∂rho P, Typical P x) ∧ ∃ x z y, ColumnRanks P x z y := by
  have hm := local_moment hx hs hl hn hd hin hw hr hφ hc ha
  have h := Smooth.local_bracket hx hs hl hn hd hin hw hr hφ hc ha
  have he := axis_grad hc (coordinates_local hx hs hn hd hin hr)
  have hgap := gap_moment hp h he
  have hrect : Rectangles (pairCount ν) := by
    apply rectangles_of_ramps ((hm (axis false)).trans (he false))
    intro a n c m
    let i : Test := .inr (.inr (.inl (a,n)))
    let j : Test := .inr (.inr (.inl (c,m)))
    exact (h i j).trans (congrArg₂ det2 (hm i).symm (hm j).symm)
  have h₅ := tripleCount_order hp hadj
  have ho : ∀ᵐ p ∂pairCount ν, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 := hp
  have houter := triple_outer ν
  have hle := houter.le.trans (hidden_le ν)
  rw [← houter] at hh
  obtain ⟨h₁,h₂,h₃,h₄⟩ := BLBC.Sweep.Paper.atom_law hgap hrect
    (hp.mono fun _ h => h.2.1) h₅ hh (hadj true) (hadj false)
  exact ⟨fun i => by rw [vectorIntegral_eq]; exact (hm i).symm,
    h,he,hgap,hrect,exterior_restrict hrect ho,h₁,h₂,h₃,h₄,typical_ae hrect ho,
    choose_columns hrect ho hgap h₅ hle hh (hadj true) (hadj false)⟩


end
end BLBC.Sweep.Local.Paper
