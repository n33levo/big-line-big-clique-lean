import BLBC.Section9.Gains

/-!
# Opposite changes of height inside an interval of positive mass
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

namespace Scene
variable {ξ : Measure ℝ} {ω : Process} {φ : ℕ → ℕ} (s : Scene ξ ω φ)

variable [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
include s

lemma effect_eq (i : Probe) (h : Pt) : effect ξ i (linear ξ h) = ∫ x, probe i x * line h x ∂ξ :=
  affine_displacement s.unit_ae (probe i).continuous h

lemma positive_test {V : Set ℝ} (ho : IsOpen V) (hv : 0 < ξ V) {p : Pt}
    (hp : ∀ x ∈ V, 0 < line p x) :
    ∃ i, tsupport (⇑(probe i)) ⊆ V ∧ 0 < effect ξ i (linear ξ p) := by
  have hm : 0 < ξ (V ∩ {x | 0 < line p x}) :=
    hv.trans_le (measure_mono fun x hx => ⟨hx,hp x hx⟩)
  obtain ⟨i,hi,h⟩ := detect_positive ho (line_cont p).measurable
    (integrable_on_unit s.unit_ae (line_cont p)) hm
  exact ⟨i,hi,by rw [s.effect_eq]; exact h⟩

lemma opposite_tests {x y : ℝ} (h : 0 < ξ (Ioo x y)) :
    ∃ a c b : ℝ, x < a ∧ a < c ∧ c < b ∧ b < y ∧ ∃ (u : Pt) (i j : Probe),
      tsupport (⇑(probe i)) ⊆ Ioo a c ∧ tsupport (⇑(probe j)) ⊆ Ioo c b ∧
      0 < effect ξ i u ∧ effect ξ j u < 0 := by
  obtain ⟨c,hc,hn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h.ne' (ae_restrict_of_ae (nearby ξ))
  obtain ⟨a,ha,ha'⟩ := exists_between hc.1
  obtain ⟨b,hb',hb⟩ := exists_between hc.2
  obtain ⟨i,hi,h₁⟩ := s.positive_test isOpen_Ioo (hn.1 a ha') (p := (c,-1))
    (fun t ht => by simp [line]; linarith [ht.2])
  obtain ⟨j,hj,h₂⟩ := s.positive_test isOpen_Ioo (hn.2 b hb') (p := (-c,1))
    (fun t ht => by simp [line]; linarith [ht.1])
  refine ⟨a,c,b,ha,ha',hb',hb,linear ξ (c,-1),i,j,hi,hj,h₁,?_⟩
  have he : linear ξ (-c,1) = -linear ξ (c,-1) := by ext <;> simp [linear] <;> ring
  rw [he,effect,map_neg] at h₂
  exact neg_pos.mp h₂

end Scene

end
end BLBC.Sweep.Layers

