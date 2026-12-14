import Paper.SmoothLimit

/-! Page 23. Test the linear gradients at finite size, before passing to
either limit. The two coordinate determinants are linear projections. -/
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

def fstTest (i : Test) (b : Bool) := if b then i else axis false
def sndTest (i : Test) (b : Bool) := if b then axis true else i
def tested (i : Test) (b : Bool) (R : ℕ) (ω : Process) :=
  ∫ x, Smooth.bump x * Jacobian.Paper.coord b (blow i ω R) x

lemma coordinate_tile (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square)
    (hn : 2 ≤ P.card) (hR : 0 < R)
    (hu : ∀ x, ‖x‖ ≤ 1 → back P.card R q x ∈ Second.polygon P)
    (D : SimpleGraph Pt) (v : Pt → Pt) (b : Bool) {x : Pt} (h : ‖x‖ < 1) :
    blow (axis b) (raw P D v q) R =ᶠ[𝓝 x] select b := by
  have hq := hu 0 (by simp)
  simp only [back,smul_zero,atOffset,add_zero] at hq
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
  change (R:ℝ)⁻¹ * (signals P q (axis b)).val ((R:ℝ) • y) = _
  rw [coordinates_raw hx hs hn b hq (hu y hy.le)]
  cases b <;> simp [select] <;> field_simp

lemma tested_finite (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square)
    (hn : 2 ≤ P.card) (hR : 0 < R)
    (hu : ∀ x, ‖x‖ ≤ 1 → back P.card R q x ∈ Second.polygon P)
    (D : SimpleGraph Pt) (v : Pt → Pt) (i : Test) (b : Bool) :
    tested i b R (raw P D v q) =
      Smooth.jac (fstTest i b) (sndTest i b) R (raw P D v q) := by
  unfold tested Smooth.jac Jacobian.pairing
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  by_cases h : ‖x‖ < 1
  · have he := (coordinate_tile hx hs hn hR hu D v b h).fderiv_eq (𝕜 := ℝ)
    cases b
    · simp only [fstTest,sndTest,Bool.false_eq_true,ite_false]
      rw [← BLBC.Sweep.Paper.ycomp]
      have he' : fderiv ℝ (blow (axis false) (raw P D v q) R) x =
          fderiv ℝ BLBC.Sweep.Paper.xmap x := he
      simp only [partials,he']
    · simp only [fstTest,sndTest,ite_true]
      rw [← BLBC.Sweep.Paper.xcomp]
      have he' : fderiv ℝ (blow (axis true) (raw P D v q) R) x =
          fderiv ℝ BLBC.Sweep.Paper.ymap x := he
      simp only [partials,he']
  · simp only [Smooth.vanishes (le_of_not_gt h),zero_mul]

theorem gradient_error (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hl : ∀ n, LineBound (A n) L)
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hd : 0 < δ)
    (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ Second.polygon (A n))
    (hw : validLists ω) (hr : Realized Q A D v ω) (hR : 0 < R) (hL : L ≤ R)
    (i : Test) (b : Bool) :
    dist (tested i b R ω) (Smooth.stat R (wedgeMark (fstTest i b) (sndTest i b)) ω) ≤
      Smooth.K * (L / (R:ℝ)) * factor (fstTest i b) (sndTest i b) * stat R 3 1 ω := by
  obtain ⟨l,q,hℓ,hq,ht,_⟩ := hr
  have hgrad : Tendsto (fun n => tested i b R (raw (A (l n)) (D (l n)) (v (l n)) (q n)))
      atTop (𝓝 (tested i b R ω)) :=
    Jacobian.Paper.distributional b (fun _ => blow_lip i _ _) (blow_lip i ω R)
      (blow_convergence ht hR i) Smooth.lip Smooth.compact
  refine le_of_tendsto_of_tendsto (hgrad.dist
    (Smooth.stat_convergence ht hw hR _)) ((stat_convergence ht hw hR 3 1).const_mul _) ?_
  filter_upwards [hℓ.eventually (back_windows hn hd hin R 1),
    (hn.comp hℓ).eventually (eventually_ge_atTop 2)] with n h h₂
  rw [tested_finite (hx _) (hs _) h₂ hR (h _ (hq n))]
  exact Smooth.jac_error (hx _) (hs _) (hl _) h₂ hR hL (h _ (hq n)) (D _) (v _) _ _

end
end BLBC.Sweep.Local.Paper
