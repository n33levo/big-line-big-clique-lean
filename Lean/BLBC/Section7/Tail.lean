import BLBC.Section7.Count

/-!
# Uniform tail bounds for the empirical velocities
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set Finset Classical
open scoped ENNReal
noncomputable section

variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {w : ℕ → Pt → Pt}
  {ξ : Measure ℝ} [NullSingletonClass ξ] {ν : ProbabilityMeasure Pt} {L t Δ B : ℕ}

lemma narrow_card (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hq : ∀ n, ∀ p ∈ A n, p ∈ square) (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (ht : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν)) (C : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ p ∈ A n, ∀ v : Pt, ‖v‖ = 1 →
      C * (narrow (A n) p v δ).card ≤ (A n).card := by
  obtain ⟨δ,hd,hs⟩ := uniform_strips he ht (by positivity : (0:ℝ) < 1 / (C+1:ℝ))
  refine ⟨δ,hd,?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hs] with n hne h p hp v hv
  have hm := h p (hq n _ hp) v hv
  rw [empirical_real (card_pos.mp hne) (thin_closed _ _).measurableSet] at hm
  change ((narrow (A n) p v δ).card:ℝ) / (A n).card < _ at hm
  have h' := (div_lt_div_iff₀ (by positivity : (0:ℝ) < (A n).card)
    (by positivity : (0:ℝ) < C+1)).mp hm
  have h'' : (C:ℝ) * (narrow (A n) p v δ).card ≤ (A n).card := by
    linarith only [h',Nat.cast_nonneg (α := ℝ) (narrow (A n) p v δ).card]
  exact_mod_cast h''


lemma fraction_bound {m n C : ℕ} (hn : 0 < n) (hC : 0 < C) (h : C*m ≤ n) :
    ENNReal.ofReal ((m:ℝ)/n) ≤ (C:ℝ≥0∞)⁻¹ := by
  have h' : (m:ℝ)/n ≤ 1/(C:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast h
  refine (ENNReal.ofReal_le_ofReal h').trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,
    ENNReal.ofReal_natCast,ENNReal.div_eq_inv_mul,mul_one]

end
end BLBC.Sweep
