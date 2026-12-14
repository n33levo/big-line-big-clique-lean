import BLBC.Section8.ZoomLimit

/-!
# The determinant identity in the stationary component
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {ω : Process} {Q : Set Pt} {L : ℕ} {δ : ℝ} {G : Test → Pt}
  {φ : ℕ → ℕ} {ν : Measure Details} [IsFiniteMeasure ν]

lemma OnCompacts.pointwise (hc : OnCompacts ω φ G) (i : Test) (x : Pt) :
    Tendsto (fun k => blow i ω (φ k).factorial x) atTop (𝓝 (evalGrad (G i) x)) :=
  (hc i {x} isCompact_singleton).tendsto_at (Set.mem_singleton x)

lemma OnCompacts.lip (hc : OnCompacts ω φ G) (i : Test) :
    LipschitzWith (bound i) (evalGrad (G i)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact le_of_tendsto ((hc.pointwise i x).dist (hc.pointwise i y))
    (.of_forall fun k => (blow_lip i ω (φ k).factorial).dist_le_mul _ _)

lemma eval_partials (p x : Pt) : partials (evalGrad p) x = p := by
  simp [partials,(evalGrad p).hasFDerivAt.fderiv,evalGrad_apply]

theorem jac_limit (hc : OnCompacts ω φ G) (i j : Test) :
    Tendsto (fun k => jac i j (φ k).factorial ω) atTop
      (𝓝 ((∫ x, cone 1 x) * det2 (G i) (G j))) := by
  have h := Jacobian.weak (cone_lip 1) (cone_compact 1)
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
  have he := (h₀.mul_const (factor i j)).mul (stat_limit ha 3 1)
  rw [zero_mul,zero_mul] at he
  have hm := stat_limit ha 1 (wedgeMark i j)
  rw [wedgeMark_integral] at hm
  have hu : dist ((∫ x, cone 1 x) * det2 (G i) (G j))
      ((∫ x, cone 1 x) * bracket (pairCount ν) (test i) (test j)) ≤ 0 := by
    refine le_of_tendsto_of_tendsto ((jac_limit hc i j).dist hm) he ?_
    filter_upwards [ht.eventually (eventually_ge_atTop L)] with k hk
    exact local_error hx hs hl hn hd hin hw hr (Nat.factorial_pos _) hk i j
  exact (mul_left_cancel₀ cone_mass.ne' (dist_eq_zero.mp (le_antisymm hu dist_nonneg))).symm

end
end BLBC.Sweep.Local

