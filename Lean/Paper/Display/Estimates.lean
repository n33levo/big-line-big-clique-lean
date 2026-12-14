import BLBC.Section8.CarrierLimit
import Manuscript.Euclidean

/-! Direct estimates with the norm and the two counts used in the submission. -/
namespace BLBC.Sweep
open Classical MeasureTheory Filter Topology Set Metric Finset
open Manuscript.Euclidean
noncomputable section
set_option maxHeartbeats 800000

/-- Equation (5.2) at every point of the closed tile, in the Euclidean norm. -/
theorem equation_5_2 {P : Finset Pt} {i j q : Pt} {L : ℕ}
    (hL : LineBound P L) (hq : q ∈ tile P i j) :
    ‖Manuscript.Euclidean.E (q - base P i j)‖ ≤ Real.sqrt 2 * L / P.card := by
  have h := mark_dist hL hq
  rw [Prod.dist_eq,max_le_iff, Real.dist_eq,Real.dist_eq] at h
  have hx := pow_le_pow_left₀ (abs_nonneg _) h.1 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) h.2 2
  rw [sq_abs] at hx hy
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Manuscript.Euclidean.norm_sq, Prod.fst_sub,Prod.snd_sub, mul_div_assoc,mul_pow,Real.sq_sqrt (by norm_num)]
  linarith

namespace Local
set_option synthInstance.maxSize 2048

/-- Equation (11.5) in uniform epsilon form. The filter first sends n to infinity
at fixed scale R, then takes R to infinity along the common sequence. -/
theorem equation_11_5 {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
    {ω : Process} {Q : Set Pt} {δ : ℝ} {G : Test → Pt}
    {φ : ℕ → ℕ} {q : ℕ → Pt} {L : ℕ}
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hl : ∀ n, LineBound (A n) L)
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hd : 0 < δ)
    (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ Second.polygon (A n))
    (hq : ∀ n, q n ∈ Q)
    (ht : Tendsto (fun n => raw (A n) (D n) (v n) (q n)) atTop (𝓝 ω))
    (hφ : StrictMono φ) (hc : OnCompacts ω φ G) (i : Test) {K : Set Pt} (hK : IsCompact K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ p in iter, ∀ z ∈ K,
      let n := p.2
      let R := (φ p.1).factorial
      |(trueSum (A n) (cut (A n) (q n) R z) (test i) -
        trueSum (A n) (cut (A n) (q n) R 0) (test i)) / R - evalGrad (G i) z| < ε := by
  intro ε he
  have h := carrier_limit hx hs hl hn hd hin hq ht hφ hc i (hK.insert 0)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ (half_pos he)] with p hp z hz
  have hz' := hp z (Set.mem_insert_of_mem 0 hz)
  have ho := hp 0 (Set.mem_insert _ _)
  rw [Real.dist_eq,abs_lt] at hz'
  rw [map_zero,Real.dist_eq,abs_lt] at ho
  change |(trueSum (A p.2) (cut (A p.2) (q p.2) (φ p.1).factorial z) (test i) -
    trueSum (A p.2) (cut (A p.2) (q p.2) (φ p.1).factorial 0) (test i)) /
      (φ p.1).factorial - evalGrad (G i) z| < ε
  have hsub : positions A q φ i p z - positions A q φ i p 0 =
      (trueSum (A p.2) (cut (A p.2) (q p.2) (φ p.1).factorial z) (test i) -
       trueSum (A p.2) (cut (A p.2) (q p.2) (φ p.1).factorial 0) (test i)) /
         (φ p.1).factorial := by
    rw [positions,positions,gainAt,gainAt,centered,centered,← sub_div,sub_sub_sub_cancel_right]
  rw [← hsub,abs_lt]
  constructor <;> linarith only [ho.1,ho.2,hz'.1,hz'.2]

end Local
end
end BLBC.Sweep

#print axioms BLBC.Sweep.equation_5_2
#print axioms BLBC.Sweep.Local.equation_11_5
