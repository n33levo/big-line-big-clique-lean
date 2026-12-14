import BLBC.Section8.Carriers

/-!
# Uniform approximation of true weighted counts in iterated limits

The outer index chooses the deterministic spatial scale. The inner
index tends to infinity along the finite realization at that scale.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


abbrev iter : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

lemma iter_ne : iter.NeBot := by
  constructor
  intro h
  have he : ∀ᶠ _p in iter, False := by rw [h]; simp
  exact (eventually_curry_iff.mp he).exists.choose_spec.exists.choose_spec

def positions (A : ℕ → Finset Pt) (q : ℕ → Pt) (φ : ℕ → ℕ)
    (i : Test) (p : ℕ × ℕ) (u : Pt) :=
  gainAt (A p.2) (q p.2) i (φ p.1).factorial u

variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {ω : Process} {Q : Set Pt} {δ : ℝ} {G : Test → Pt}
  {φ : ℕ → ℕ} {q : ℕ → Pt} {L : ℕ}

theorem carrier_limit (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hl : ∀ n, LineBound (A n) L)
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hd : 0 < δ)
    (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ Second.polygon (A n))
    (hq : ∀ n, q n ∈ Q)
    (ht : Tendsto (fun n => raw (A n) (D n) (v n) (q n)) atTop (𝓝 ω))
    (hφ : StrictMono φ) (hc : OnCompacts ω φ G) (i : Test) {K : Set Pt} (hK : IsCompact K) :
    TendstoUniformlyOn (positions A q φ i) (evalGrad (G i)) iter K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
  have herr : Tendsto (fun k => L * ‖test i‖ / ((φ k).factorial:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (factorial_tendsto_atTop.comp hφ.tendsto_atTop))
  apply eventually_curry_iff.mpr
  have he' : 0 < ε/3 := by positivity
  filter_upwards [herr.eventually_lt_const he',
    Metric.tendstoUniformlyOn_iff.mp (hc i K hK) _ he'] with k h₁ h₂
  let R := (φ k).factorial
  have hu := blow_convergence ht (Nat.factorial_pos (φ k)) i K hK
  filter_upwards [hn.eventually (eventually_ge_atTop 2),back_windows hn hd hin R C,
    Metric.tendstoUniformlyOn_iff.mp hu _ he'] with n hcard h h₃ u hu'
  have hh := gain_error (hx n) (hs n) hcard (hl n) (D n) (v n) (q n) i R u
    (h _ (hq n) u (hC _ hu'))
  apply lt_of_le_of_lt (dist_triangle4 _ (blow i ω R u)
    (blow i (raw (A n) (D n) (v n) (q n)) R u) _)
  change dist _ _ + dist _ _ + dist _ (gainAt (A n) (q n) i R u) < _
  linarith only [h₂ u hu',h₃ u hu',hh,h₁]

lemma iter_diag {ι : Type} [Countable ι] (f : ℕ × ℕ → ι → ℝ) (a : ι → ℝ)
    (ht : ∀ i, Tendsto (fun p => f p i) iter (𝓝 (a i))) :
    ∃ θ : ℕ → ℕ × ℕ, Tendsto θ atTop (atTop ×ˢ atTop) ∧
      ∀ i, Tendsto (fun j => f (θ j) i) atTop (𝓝 (a i)) := by
  have hf : Tendsto f iter (𝓝 a) := tendsto_pi_nhds.mpr ht
  have hn : NeBot (𝓝 a ⊓ Filter.map f (atTop ×ˢ atTop)) :=
    (iter_ne.map f).mono (le_inf hf (Filter.map_mono curry_le_prod))
  obtain ⟨θ,hθ,h⟩ := exists_seq_comp_tendsto hn
  exact ⟨θ,hθ,tendsto_pi_nhds.mp h⟩

end
end BLBC.Sweep.Local

