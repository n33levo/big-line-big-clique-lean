import BLBC.Section9.Strip

/-!
# One finite labeling for all the limits in the restriction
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

def Labels {M : ℕ} (e : Fin M → Pt) (S : Finset Pt) :=
  Function.Injective e ∧ (∀ i, e i ∈ S) ∧ (∀ p ∈ S, ∃ i, e i = p)

lemma labels_of_card {M : ℕ} {S : Finset Pt} (h : S.card = M) :
    ∃ e : Fin M → Pt, Labels e S := by
  let f := (Finset.equivFinOfCardEq h).symm
  exact ⟨fun i => (f i).val,Subtype.val_injective.comp f.injective,
    fun i => (f i).property,fun p hp => ⟨f.symm ⟨p,hp⟩,by simp⟩⟩

structure Layer (s : Scene ξ ω φ) (l r : ℝ) (R : ℕ) (u v : Pt) where
  M : ℕ
  e : Fin M → ℕ → Pt
  data : Fin M → EndMark
  card : ∀ᶠ n in along, (s.layerSet l r R u v n).card = M
  labels : ∀ᶠ n in along, Labels (fun i => e i n) (s.layerSet l r R u v n)
  conv : ∀ i, Tendsto (fun n => s.endpoint n (e i n)) along (𝓝 (data i))
  twoSided : ∀ i, near ξ (data i).1

theorem layer_exists (s : Scene ξ ω φ) (l r : ℝ) (R : ℕ) (u v : Pt) :
    Nonempty (Layer s l r R u v) := by
  have hb : ∀ᶠ n in along, ∃ M ∈ (Finset.range (s.windowCount R u v + 1) : Set ℕ),
      (s.layerSet l r R u v n).card = M :=
    (s.layer_size l r R u v).mono fun _ h => ⟨_,mem_range.mpr (Nat.lt_succ_of_le h),rfl⟩
  obtain ⟨M,_,hM⟩ := (Ultrafilter.eventually_exists_mem_iff (Finset.range _).finite_toSet).mp hb
  obtain ⟨f,hf⟩ := choose_along (hM.mono fun _ h => labels_of_card h)
  have hlim (i : Fin M) := s.layer_limit (k := fun n => f n i) (hf.mono fun _ h => h.2.1 i)
  choose a ha hnear using hlim
  exact ⟨⟨M,fun i n => f n i,a,hM,hf,ha,hnear⟩⟩

namespace Layer
variable (w : Layer s l r R u v)

def x (i : Fin w.M) := (w.data i).1
def vel (i : Fin w.M) := (w.data i).2
def speed (i : Fin w.M) := transverse (Scene.slopeAt ξ ω) (w.vel i)

lemma xlim (i : Fin w.M) : Tendsto (fun n => (w.e i n).1) along (𝓝 (w.x i)) :=
  (w.conv i).fst_nhds

lemma vlim (i : Fin w.M) : Tendsto (fun n => s.v n (w.e i n)) along (𝓝 (w.vel i)) :=
  (w.conv i).snd_nhds

lemma entry (i : Fin w.M) :
    ∀ᶠ n in along, w.e i n ∈ s.P n ∧ s.inStrip R u v n (w.e i n) :=
  w.labels.mono fun _ h =>
    ⟨(strip_mem.mp (h.2.1 i)).1,(strip_mem.mp (h.2.1 i)).2.2⟩

lemma cross [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    {i j : Fin w.M} (h : w.x i < w.x j) :
    s.Nearby (fun n => (w.e i n,w.e j n)) :=
  s.lemma_9_2 (w.twoSided i) h (w.xlim i) (w.xlim j) (w.entry i) (w.entry j)

lemma no_edge_deleted [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (i j : Fin w.M) (h : w.x i ≠ w.x j) :
    ∀ᶠ n in along, ¬ (s.D n).Adj (w.e i n) (w.e j n) := by
  rcases h.lt_or_gt with h|h
  · exact s.no_deletion (w.cross h)
  exact (s.no_deletion (w.cross h)).mono fun _ h' e => h' e.symm

end Layer

end
end BLBC.Sweep.Layers

