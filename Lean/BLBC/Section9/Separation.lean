import BLBC.Section9.Normals

/-!
# A unit separator in transverse velocity coordinates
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

def lower := Finset.univ.filter fun i : Fin w.M => ∀ᶠ n in along, offsetY (s.base n) (w.e i n) ≤ 0
def upper := Finset.univ \ w.lower

lemma lower_iff {i : Fin w.M} : i ∈ w.lower ↔ ∀ᶠ n in along, offsetY (s.base n) (w.e i n) ≤ 0 :=
  by simp only [lower,mem_filter,Finset.mem_univ,true_and]

lemma upper_iff {i : Fin w.M} : i ∈ w.upper ↔ ∀ᶠ n in along, 0 < offsetY (s.base n) (w.e i n) := by
  simp only [upper,Finset.mem_sdiff,Finset.mem_univ,true_and,w.lower_iff]
  rw [← Ultrafilter.frequently_iff_eventually (p := fun n => 0 < offsetY (s.base n) (w.e i n))]
  simp only [Filter.Frequently,not_lt]

variable {w} (H : Height w)

lemma finite_sep :
    ∀ᶠ n in along, ∃ z ∈ normals,
      (∀ i ∈ w.lower, valueAt z (w.e i n).1 (rescaleY (H.line n) (H.den n) (w.e i n)) ≤ 0) ∧
      ∀ i ∈ w.upper, 0 ≤ valueAt z (w.e i n).1 (rescaleY (H.line n) (H.den n) (w.e i n)) := by
  have hlo := (eventually_all_finite w.lower.finite_toSet).mpr
    (fun i hi => w.lower_iff.mp hi)
  have hup := (eventually_all_finite w.upper.finite_toSet).mpr
    (fun i hi => w.upper_iff.mp hi)
  filter_upwards [hlo,hup,H.pos] with n hl hu hp
  obtain ⟨a,b,c,he,ha,hb⟩ := exists_unit_separator w.lower w.upper (fun i => (w.e i n).1)
    (fun i => rescaleY (H.line n) (H.den n) (w.e i n))
    ((H.line n).2-(s.base n).2) ((H.line n).1-(s.base n).1) (H.den n)
    (.inr (.inr hp.ne')) (fun i hi => by rw [middle_eq _ _ hp]; exact hl i hi)
    (fun i hi => by rw [middle_eq _ _ hp]; exact (hu i hi).le)
  exact ⟨(a,b,c),he,ha,hb⟩

theorem height_separator :
    ∃ z ∈ normals, (∀ i ∈ w.lower, valueAt z (w.x i) (H.val i) ≤ 0) ∧
      ∀ i ∈ w.upper, 0 ≤ valueAt z (w.x i) (H.val i) := by
  obtain ⟨f,hf⟩ := choose_along (finite_sep H)
  obtain ⟨z,hz,ht⟩ := compact_along normals_compact (hf.mono fun _ h => h.1)
  refine ⟨z,hz,fun i hi => ?_,fun i hi => ?_⟩
  · exact le_of_tendsto (value_limit ht (w.xlim i) (H.lim i)) (hf.mono fun _ h => h.2.1 i hi)
  · exact ge_of_tendsto (value_limit ht (w.xlim i) (H.lim i)) (hf.mono fun _ h => h.2.2 i hi)

theorem velocity_separator [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hm : s.threshold ≤ w.M) (hl : s.L < w.M) {i j : Fin w.M} (hij : w.x i < w.x j) :
    ∃ z ∈ normals, (∀ i ∈ w.lower, valueAt z (w.x i) (w.speed i) ≤ 0) ∧
      ∀ i ∈ w.upper, 0 ≤ valueAt z (w.x i) (w.speed i) := by
  obtain ⟨h⟩ := w.height_exists hl hij
  obtain ⟨a,b,c,hplane⟩ := plane h hm
  obtain ⟨z,hz,h₁,h₂⟩ := height_separator h
  obtain ⟨s,t,v,he,ha,hb⟩ := separator_xu w.lower w.upper w.x h.val w.speed z.1 z.2.1 z.2.2
    (normal_ne hz) h₁ h₂ a b c (fun i _ => hplane i)
  exact ⟨(s,t,v),he,ha,hb⟩

end Layer

end
end BLBC.Sweep.Layers

