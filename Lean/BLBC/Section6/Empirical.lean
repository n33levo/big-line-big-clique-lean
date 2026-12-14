import BLBC.Section4.Weak
import BLBC.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Support

/-!
# Empirical probabilities and their weak limits
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset Classical
open scoped ENNReal
noncomputable section

variable {E : Type} [MeasurableSpace E] [Nonempty E]

/-- The value at the empty set only supplies an initial term.
All counting formulas require a nonempty configuration. -/
def empirical (S : Finset Pt) (f : Pt → E) : ProbabilityMeasure E :=
  if h : S.Nonempty then
    ⟨(S.card:ℝ≥0∞)⁻¹ • ∑ p ∈ S, Measure.dirac (f p), by
      constructor
      have hp := card_pos.mpr h
      simp [smul_apply,sum_apply,ENNReal.inv_mul_cancel (by positivity : (S.card:ℝ≥0∞) ≠ 0)
        (by finiteness)]⟩
  else ⟨Measure.dirac (Classical.arbitrary E),inferInstance⟩

variable {S : Finset Pt} {f : Pt → E} {V : Set E}

lemma empirical_apply (hs : S.Nonempty) (hv : MeasurableSet V) :
    (empirical S f : Measure E) V = ENNReal.ofReal (((S.filter fun p => f p ∈ V).card:ℝ) / S.card) := by
  simp only [empirical,hs,↓reduceDIte]
  have hp := card_pos.mpr hs
  simp only [ProbabilityMeasure.coe_mk,smul_apply,smul_eq_mul,sum_apply,Measure.dirac_apply' _ hv,
    Set.indicator,Pi.one_apply,sum_boole,ENNReal.ofReal_div_of_pos (by positivity : 0 < (S.card:ℝ)),
    ENNReal.ofReal_natCast]
  rw [ENNReal.div_eq_inv_mul]

lemma empirical_real (hs : S.Nonempty) (hv : MeasurableSet V) :
    (empirical S f : Measure E).real V = ((S.filter fun p => f p ∈ V).card:ℝ) / S.card := by
  rw [measureReal_def,empirical_apply hs hv,ENNReal.toReal_ofReal (by positivity)]

lemma empirical_mem (hs : S.Nonempty) (hv : MeasurableSet V)
    (hp : 0 < (empirical S f : Measure E) V) : ∃ p ∈ S, f p ∈ V := by
  by_contra! h
  rw [empirical_apply hs hv,filter_eq_empty_iff.mpr h] at hp
  simp at hp

variable [MetricSpace E] [BorelSpace E] [SecondCountableTopology E]
  {S' : ℕ → Finset Pt} {g : ℕ → Pt → E} {μ : ProbabilityMeasure E}

lemma extract_empirical {K : Set E} (hk : IsCompact K)
    (hs : ∀ᶠ n in atTop, (S' n).Nonempty ∧ ∀ p ∈ S' n, g n p ∈ K) :
    ∃ ν : ProbabilityMeasure E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => empirical (S' (φ n)) (g (φ n))) atTop (𝓝 ν) := by
  have hcompact := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ => 0) (K := fun _ => K) tendsto_const_nhds (fun _ => hk) (.inl inferInstance)
  have h : ∀ᶠ n in atTop, empirical (S' n) (g n) ∈
      {ν : ProbabilityMeasure E | ∀ _ : ℕ, ν Kᶜ ≤ 0} := by
    filter_upwards [hs] with n hn k
    apply le_of_eq
    rw [ProbabilityMeasure.null_iff_toMeasure_null]
    by_contra he
    obtain ⟨p,hp,h⟩ := empirical_mem hn.1 hk.measurableSet.compl (pos_iff_ne_zero.mpr he)
    exact h (hn.2 p hp)
  obtain ⟨ν,_,φ,hφ,ht⟩ := hcompact.tendsto_subseq' h.frequently
  exact ⟨ν,φ,hφ,ht⟩

end
end BLBC.Sweep
