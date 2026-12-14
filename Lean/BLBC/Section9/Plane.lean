import BLBC.Section9.Multiplicity

/-!
# Applying Lemma 3.1 to an actual finite restriction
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

def Scene.threshold (s : Scene ξ ω φ) := (lemma_3_1 s.pred s.L s.Δ s.B).choose

namespace Layer
variable {w : Layer s l r R u v} (H : Height w) [IsProbabilityMeasure ξ] [NullSingletonClass ξ]

def assign (w : Layer s l r R u v) (n : ℕ) (f : Fin w.M → ℝ) :=
  Function.extend (fun i => w.e i n) f (fun _ => 0)

theorem lift_hyp :
    ∀ᶠ n in along, LiftHyp s.L s.t s.Δ s.B (s.P n) (s.D n) (s.layerSet l r R u v n)
      (w.assign n w.x) (w.assign n H.val) (w.assign n w.speed) := by
  have hnd : ∀ᶠ n in along, ∀ i j, w.x i ≠ w.x j → ¬ (s.D n).Adj (w.e i n) (w.e j n) := by
    simp only [Filter.eventually_all]
    exact w.no_edge_deleted
  filter_upwards [w.labels,all_blockers H,hnd] with n hl hs hd
  have he (f : Fin w.M → ℝ) (i) : w.assign n f (w.e i n) = f i :=
    hl.1.extend_apply f _ i
  have hc : BlockerClosed (s.P n) (s.layerSet l r R u v n) :=
    (strip_restriction _ _ _ _ _).blockerClosed
  apply lift_of_segments s.thm (s.adm n) hc
  · intro h
    apply H.span
    apply h.subset
    rintro _ ⟨i,rfl⟩
    exact ⟨w.e i n,hl.2.1 i,by simp only [he]⟩
  · intro a ha b hb c hc' h
    have hmem := hc.2 a ha b hb c hc' h
    obtain ⟨i,rfl⟩ := hl.2.2 a ha
    obtain ⟨j,rfl⟩ := hl.2.2 b hb
    obtain ⟨k,rfl⟩ := hl.2.2 c hmem
    simp only [he]
    exact (hs i j k h).1
  · intro a ha b hb
    obtain ⟨i,rfl⟩ := hl.2.2 a ha
    obtain ⟨j,rfl⟩ := hl.2.2 b hb
    simp only [he]
    exact hd i j
  · intro a ha b hb hne c hc' h
    have hmem := hc.2 a ha b hb c hc' h
    obtain ⟨i,rfl⟩ := hl.2.2 a ha
    obtain ⟨j,rfl⟩ := hl.2.2 b hb
    obtain ⟨k,rfl⟩ := hl.2.2 c hmem
    simp only [he] at hne ⊢
    exact (hs i j k h).2 hne

theorem plane (hm : s.threshold ≤ w.M) :
    ∃ a b c : ℝ, ∀ i, w.speed i = a + b * w.x i + c * H.val i := by
  obtain ⟨n,h,hl,hc⟩ := ((lift_hyp H).and (w.labels.and w.card)).exists
  obtain ⟨a,b,c,he⟩ := (lemma_3_1 s.pred s.L s.Δ s.B).choose_spec _ _ _ _ _ _ h (hc.symm ▸ hm)
  refine ⟨a,b,c,fun i => ?_⟩
  have he' := he _ (hl.2.1 i)
  simpa only [assign,hl.1.extend_apply] using he'

end Layer

end
end BLBC.Sweep.Layers

