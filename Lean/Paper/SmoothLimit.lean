import Paper.SmoothTiles

/-! The Jacobian on page 23. First fix the spatial radius and let the
configuration grow. Then pass along the radii of Lemma 11.1. -/
namespace BLBC.Sweep.Local.Paper.Smooth
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 900000

variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {q : ℕ → Pt} {ω : Process} {Q : Set Pt} {L R : ℕ} {δ : ℝ} {G : Test → Pt}
  {φ : ℕ → ℕ} {ν : Measure Details} [IsFiniteMeasure ν]

lemma jac_convergence (ht : Tendsto (fun n => raw (A n) (D n) (v n) (q n)) atTop (𝓝 ω))
    (hR : 0 < R) (i j : Test) :
    Tendsto (fun n => jac i j R (raw (A n) (D n) (v n) (q n))) atTop (𝓝 (jac i j R ω)) :=
  Jacobian.weak lip compact
    (fun _ => blow_lip i _ _) (fun _ => blow_lip j _ _) (blow_lip i ω R) (blow_lip j ω R)
    (blow_convergence ht hR i) (blow_convergence ht hR j)

lemma stat_convergence (ht : Tendsto (fun n => raw (A n) (D n) (v n) (q n)) atTop (𝓝 ω))
    (hw : validLists ω) (hR : 0 < R) (f : C(Details,ℝ)) :
    Tendsto (fun n => stat R f (raw (A n) (D n) (v n) (q n))) atTop (𝓝 (stat R f ω)) := by
  have hv : finiteLists ω := fun h => ⟨_,mt (hw h _).mp (lt_irrefl _)⟩
  simp_rw [stat_eq]
  exact (vague ht hv ((weight_cont f).comp (shrink_cont R)) (comp_shrink_compact hR f)).div_const _

theorem local_error (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hl : ∀ n, LineBound (A n) L)
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hd : 0 < δ)
    (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ Second.polygon (A n))
    (hw : validLists ω) (hr : Realized Q A D v ω) (hR : 0 < R) (hL : L ≤ R)
    (i j : Test) : dist (jac i j R ω) (stat R (wedgeMark i j) ω) ≤
      K * (L / (R:ℝ)) * factor i j * Local.stat R 3 1 ω := by
  obtain ⟨l,q,hℓ,hq,ht,_⟩ := hr
  refine le_of_tendsto_of_tendsto ((jac_convergence ht hR i j).dist
    (stat_convergence ht hw hR (wedgeMark i j))) ((Local.stat_convergence ht hw hR 3 1).const_mul _) ?_
  filter_upwards [hℓ.eventually (back_windows hn hd hin R 1),
    (hn.comp hℓ).eventually (eventually_ge_atTop 2)] with n h h₂
  exact jac_error (hx _) (hs _) (hl _) h₂ hR hL (h _ (hq n)) (D _) (v _) i j

theorem jac_limit (hc : OnCompacts ω φ G) (i j : Test) :
    Tendsto (fun k => jac i j (φ k).factorial ω) atTop
      (𝓝 ((∫ x, bump x) * det2 (G i) (G j))) := by
  have h := Jacobian.weak lip compact
    (fun k => blow_lip i ω (φ k).factorial) (fun k => blow_lip j ω (φ k).factorial)
    (hc.lip i) (hc.lip j) (hc i) (hc j)
  simp only [eval_partials,integral_mul_const] at h
  exact h

theorem local_bracket (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hl : ∀ n, LineBound (A n) L)
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hd : 0 < δ)
    (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ Second.polygon (A n))
    (hw : validLists ω) (hr : Realized Q A D v ω) (hφ : StrictMono φ)
    (hc : OnCompacts ω φ G) (ha : OnPlane ω φ ν) (i j : Test) :
    bracket (pairCount ν) (test i) (test j) = det2 (G i) (G j) := by
  have ht := factorial_tendsto_atTop.comp hφ.tendsto_atTop
  have h₀ : Tendsto (fun k => (L:ℝ) / ((φ k).factorial:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  have he := ((h₀.const_mul (K:ℝ)).mul_const (factor i j)).mul (Local.stat_limit ha 3 1)
  rw [mul_zero,zero_mul,zero_mul] at he
  have hm := stat_limit ha (wedgeMark i j)
  rw [wedgeMark_integral] at hm
  have hu : dist ((∫ x, bump x) * det2 (G i) (G j))
      ((∫ x, bump x) * bracket (pairCount ν) (test i) (test j)) ≤ 0 := by
    refine le_of_tendsto_of_tendsto ((jac_limit hc i j).dist hm) he ?_
    filter_upwards [ht.eventually (eventually_ge_atTop L)] with k hk
    exact local_error hx hs hl hn hd hin hw hr (Nat.factorial_pos _) hk i j
  exact (mul_left_cancel₀ positive.ne' (dist_eq_zero.mp (le_antisymm hu dist_nonneg))).symm

end
end BLBC.Sweep.Local.Paper.Smooth
