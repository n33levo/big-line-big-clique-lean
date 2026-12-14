import BLBC.Section9.Heights

/-!
# Simultaneous closed and open segment statements for the lift
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

variable {ξ : Measure ℝ} {ω : Process} {φ : ℕ → ℕ} {s : Scene ξ ω φ}
  {l r : ℝ} {R : ℕ} {u v : Pt}

namespace Layer
variable (w : Layer s l r R u v)

variable [IsProbabilityMeasure ξ] [NullSingletonClass ξ] {w}

def projected (H : Height w) (i : Fin w.M) : Pt := (w.x i,H.val i)
def lifted (H : Height w) (i : Fin w.M) : Pt3 := (w.x i,H.val i,w.speed i)

variable (H : Height w) {i j k : Fin w.M}

lemma ordered_transfer (hij : w.x i ≤ w.x j)
    (h : ∀ᶠ n in along, w.e k n ∈ openSegment ℝ (w.e i n) (w.e j n)) :
    projected H k ∈ segment ℝ (projected H i) (projected H j) ∧
    (w.x i ≠ w.x j → lifted H k ∈ openSegment ℝ (lifted H i) (lifted H j)) := by
  obtain ⟨θ,hθ⟩ := choose_along (h.mono fun _ e => mem_openSegment_iff'.mp e)
  have hb : ∀ᶠ n in along, θ n ∈ Icc (0:ℝ) 1 := hθ.mono fun _ t => ⟨t.1.le,t.2.1.le⟩
  obtain ⟨a,ha,ht⟩ := compact_along isCompact_Icc hb
  have ht' : Tendsto (fun n => 1 - θ n) along (𝓝 (1-a)) := tendsto_const_nhds.sub ht
  have hx : w.x k = (1-a)*w.x i + a*w.x j := by
    apply tendsto_nhds_unique_of_eventuallyEq (w.xlim k)
      ((ht'.mul (w.xlim i)).add (ht.mul (w.xlim j)))
    filter_upwards [hθ] with n hn
    rw [hn.2.2]
    rfl
  have hh : H.val k = (1-a)*H.val i + a*H.val j := by
    apply tendsto_nhds_unique_of_eventuallyEq (H.lim k)
      ((ht'.mul (H.lim i)).add (ht.mul (H.lim j)))
    filter_upwards [hθ] with n hn
    rw [hn.2.2,rescale_mix]
  constructor
  · rw [segment_eq_image]
    exact ⟨a,ha,(Prod.ext hx hh).symm⟩
  intro hne
  have hi := w.cross (lt_of_le_of_ne hij hne)
  have he := s.strict_blocker hi (((w.entry k).and h).mono fun _ t => ⟨t.1.1,t.2⟩)
    (w.xlim i) (w.xlim j) (w.xlim k)
  have h₁ : 0 < a := ha.1.lt_of_ne (fun e => he.1.ne' (by simpa [← e] using hx))
  have h₂ : a < 1 := ha.2.lt_of_ne (fun e => he.2.ne (by simpa [e] using hx))
  have hv := s.velocity_lerp hi (((w.entry k).and hθ).mono fun _ t => ⟨t.1.1,t.2⟩)
    ht (w.vlim i) (w.vlim j) (w.vlim k)
  rw [openSegment_eq_image]
  exact ⟨a,⟨h₁,h₂⟩,(Prod.ext hx (Prod.ext hh hv)).symm⟩

theorem all_blockers :
    ∀ᶠ n in along, ∀ i j k, w.e k n ∈ openSegment ℝ (w.e i n) (w.e j n) →
      projected H k ∈ segment ℝ (projected H i) (projected H j) ∧
      (w.x i ≠ w.x j → lifted H k ∈ openSegment ℝ (lifted H i) (lifted H j)) := by
  simp only [Filter.eventually_all]
  intro i j k
  rcases either_along (fun n => w.e k n ∈ openSegment ℝ (w.e i n) (w.e j n)) with h|h
  · apply Eventually.of_forall
    intro n _
    rcases le_total (w.x i) (w.x j) with hx|hx
    · exact ordered_transfer H hx h
    have he := ordered_transfer (k := k) H hx
      (h.mono fun n e => by rwa [openSegment_symm])
    rw [segment_symm,openSegment_symm]
    exact ⟨he.1,fun hne => he.2 hne.symm⟩
  · exact h.mono fun _ e h' => (e h').elim

end Layer

end
end BLBC.Sweep.Layers

