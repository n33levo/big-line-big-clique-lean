import BLBC.Section9.Growth

/-!
# The velocity separator at every sufficiently large averaging scale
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

def transverseAt (ξ : Measure ℝ) (ω : Process) (p : EndMark) :=
  transverse (Scene.slopeAt ξ ω) p.2

def signAt (ξ : Measure ℝ) (ω : Process) (z : Pt3) (p : EndMark) :=
  valueAt z p.1 (transverseAt ξ ω p)

def orient (b : Bool) (x : ℝ) := if b then x else -x

def Separates (s : Scene ξ ω φ) (l r : ℝ) (k : ℕ) (z : Pt3) :=
  ∀ (b : Bool) (p : ℕ → Pt) (y : EndMark),
    (∀ᶠ n in along, p n ∈ s.slab l r k n ∧ 0 < orient b (offsetY (s.base n) (p n))) →
    Tendsto (fun n => s.endpoint n (p n)) along (𝓝 y) →
    0 ≤ orient b (signAt ξ ω z y)

namespace Layer
variable (w : Layer s l r R u v)

lemma x_distinct {a b : ℝ} (hab : a < b)
    (h : ∀ᶠ n in along, (∃ p ∈ s.layerSet l r R u v n, p.1 < a) ∧
      (∃ p ∈ s.layerSet l r R u v n, b < p.1)) :
    ∃ i j, w.x i < w.x j := by
  have he : ∀ᶠ n in along, ∃ i j, (w.e i n).1 < a ∧ b < (w.e j n).1 := by
    filter_upwards [w.labels,h] with n hn hh
    obtain ⟨⟨p,hp,h₁⟩,q,hq,h₂⟩ := hh
    obtain ⟨i,rfl⟩ := hn.2.2 p hp
    obtain ⟨j,rfl⟩ := hn.2.2 q hq
    exact ⟨i,j,h₁,h₂⟩
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp he
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hi
  exact ⟨i,j,lt_of_le_of_lt (le_of_tendsto (w.xlim i) (hj.mono fun _ h => h.1.le))
    (hab.trans_le (ge_of_tendsto (w.xlim j) (hj.mono fun _ h => h.2.le)))⟩

lemma labeled {p : ℕ → Pt} (h : ∀ᶠ n in along, p n ∈ s.layerSet l r R u v n) :
    ∃ i, ∀ᶠ n in along, w.e i n = p n :=
  Ultrafilter.eventually_exists_iff.mp ((w.labels.and h).mono fun n hn => hn.1.2.2 (p n) hn.2)

end Layer

namespace Scene
variable [IsProbabilityMeasure ξ] [NullSingletonClass ξ] (s : Scene ξ ω φ)

theorem scale_separator (h : rich ξ l r) :
    ∀ᶠ k in atTop, ∃ z ∈ normals, Separates s l r k z := by
  obtain ⟨a,b,hab,hs⟩ := s.separated h
  filter_upwards [hs,s.enough h (max s.threshold s.L)] with k hk hm
  obtain ⟨w⟩ := layer_exists s l r (φ k).factorial (verticalMove ξ (-1)) (verticalMove ξ 1)
  obtain ⟨i,j,hij⟩ := w.x_distinct hab hk
  obtain ⟨_,hn,he⟩ := (hm.and w.card).exists
  rw [slab,he,max_lt_iff] at hn
  obtain ⟨z,hz,h₁,h₂⟩ := Layer.velocity_separator (w := w) hn.1.le hn.2 hij
  refine ⟨z,hz,fun b p y hp ht => ?_⟩
  obtain ⟨t,ht'⟩ := w.labeled (hp.mono fun _ h => h.1)
  have ey : w.data t = y := tendsto_nhds_unique_of_eventuallyEq (w.conv t) ht
    (ht'.mono fun n e => congrArg (s.endpoint n) e)
  rw [← ey]
  have h₃ : ∀ᶠ n in along, 0 < orient b (offsetY (s.base n) (w.e t n)) := by
    filter_upwards [ht',hp] with n h₄ h₅
    rw [h₄]; exact h₅.2
  cases b
  · simp only [orient,Bool.false_eq_true,ite_false,neg_pos] at h₃
    exact neg_nonneg.mpr (h₁ t (w.lower_iff.mpr (h₃.mono fun _ h => h.le)))
  · exact h₂ t (w.upper_iff.mpr h₃)

end Scene

end
end BLBC.Sweep.Layers

