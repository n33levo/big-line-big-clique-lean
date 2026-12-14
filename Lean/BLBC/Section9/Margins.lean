import BLBC.Section9.Separation

/-!
# Probes in both margins and two disjoint interior intervals
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

def verticalMove (ξ : Measure ℝ) (t : ℝ) := linear ξ (t,0)

def strength (ξ : Measure ℝ) (i : Probe) := ∫ x, probe i x ∂ξ

def rich (ξ : Measure ℝ) (l r : ℝ) :=
  0 < ξ (Iio l) ∧ 0 < ξ (Ioo l r) ∧ 0 < ξ (Ioi r)

variable {ξ : Measure ℝ} {l r : ℝ} {i : Probe}

lemma positive_probe [IsFiniteMeasure ξ] {V : Set ℝ} (ho : IsOpen V) (h : 0 < ξ V) :
    ∃ i, tsupport (⇑(probe i)) ⊆ V ∧ 0 < strength ξ i := by
  obtain ⟨i,hi,hh⟩ := detect_positive (μ := ξ) (g := fun _ => 1) ho measurable_const
    (integrable_const _) (by simpa using h)
  exact ⟨i,hi,by simpa [strength] using hh⟩

def Margin (ξ : Measure ℝ) (l r : ℝ) (i j : Probe) :=
  tsupport (⇑(probe i)) ⊆ Iio l ∧ tsupport (⇑(probe j)) ⊆ Ioi r ∧
  0 < strength ξ i ∧ 0 < strength ξ j

lemma margins [IsFiniteMeasure ξ] (h : rich ξ l r) : ∃ i j, Margin ξ l r i j := by
  obtain ⟨i,hi,h₁⟩ := positive_probe isOpen_Iio h.1
  obtain ⟨j,hj,h₂⟩ := positive_probe isOpen_Ioi h.2.2
  exact ⟨i,j,hi,hj,h₁,h₂⟩

lemma inside_tests [IsFiniteMeasure ξ] [NullSingletonClass ξ] (h : rich ξ l r) :
    ∃ a b, a < b ∧ ∃ i j, tsupport (⇑(probe i)) ⊆ Ioo l a ∧
      tsupport (⇑(probe j)) ⊆ Ioo b r ∧ 0 < strength ξ i ∧ 0 < strength ξ j := by
  obtain ⟨b,hb,hb'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h.2.1.ne'
    (ae_restrict_of_ae (nearby ξ))
  obtain ⟨a,ha,ha'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hb'.1 l hb.1).ne'
    (ae_restrict_of_ae (nearby ξ))
  obtain ⟨i,hi,h₁⟩ := positive_probe isOpen_Ioo (ha'.1 l ha.1)
  obtain ⟨j,hj,h₂⟩ := positive_probe isOpen_Ioo (hb'.2 r hb.2)
  exact ⟨a,b,ha.2,i,j,hi,hj,h₁,h₂⟩

namespace Scene

variable [IsProbabilityMeasure ξ] [NullSingletonClass ξ] {ω : Process} {φ : ℕ → ℕ}
  (s : Scene ξ ω φ)

include s in
lemma vertical_effect (i : Probe) (a : ℝ) :
    effect ξ i (verticalMove ξ a) = strength ξ i * a := by
  rw [verticalMove,s.effect_eq]
  simp only [line,zero_mul,add_zero,integral_mul_const,strength]

lemma strip_growth (hi : 0 < strength ξ i) (M : ℝ) :
    ∀ᶠ k in atTop, ∀ᶠ n in along,
      s.cost (φ k).factorial (verticalMove ξ (-1)) n i + M <
        s.cost (φ k).factorial (verticalMove ξ 1) n i := by
  apply s.large_gain
  rw [s.vertical_effect,s.vertical_effect]
  linarith

end Scene

end
end BLBC.Sweep.Layers

