import BLBC.Section9.Realization

/-!
# In a bounded window a pair has an occupied limiting slot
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

def Nearby (i : ℕ → Index) :=
  ∃ R, ∀ᶠ n in along, i n ∈ pairs (s.P n) ∧ ‖s.loc n (i n)‖ ≤ R

lemma slot_limit {i : ℕ → Index} (hi : s.Nearby i) :
    ∃ h k, ω ∈ occupied h k ∧
      Tendsto (fun n => s.mark n (i n)) along (𝓝 (atSlot ω h k)) := by
  obtain ⟨R,hR⟩ := hi
  have hc : ∀ᶠ n in along, ∃ h ∈ (box R : Set Grid), i n ∈ cluster (s.P n) h (s.q n) := by
    filter_upwards [hR] with n hn
    exact ⟨_,grid_mem hn.2,cluster_iff.mpr ⟨hn.1,rfl⟩⟩
  obtain ⟨h,_,hh⟩ := (Ultrafilter.eventually_exists_mem_iff (box R).finite_toSet).mp hc
  have hf : finiteLists ω := fun g => ⟨size ω g,mt (s.valid g _).mp (lt_irrefl _)⟩
  have hk : ∀ᶠ n in along, ∃ k ∈ (Finset.range (size ω h) : Set ℕ),
      atSlot (raw (s.P n) (s.D n) (s.v n) (s.q n)) h k = s.mark n (i n) := by
    filter_upwards [hh,(size_stable s.conv hf h).filter_mono along_le] with n hn he
    obtain ⟨k,hk,ek⟩ := slot_of_cluster (s.unit n) (s.D n) (s.v n) hn
    exact ⟨k,mem_range.mpr (hk.trans_eq he),ek⟩
  obtain ⟨k,hk',he⟩ := (Ultrafilter.eventually_exists_mem_iff (Finset.range _).finite_toSet).mp hk
  exact ⟨h,k,(s.valid h k).mpr (mem_range.mp hk'),
    (((atSlot_cont h k).tendsto ω).comp (s.conv.mono_left along_le)).congr' he⟩

lemma slot_approx {h : Grid} {k : ℕ} (hk : ω ∈ occupied h k) :
    ∃ i : ℕ → Index, (∀ᶠ n in along, i n ∈ pairs (s.P n)) ∧
      Tendsto (fun n => s.mark n (i n)) along (𝓝 (atSlot ω h k)) := by
  have ht := ((occupied_stable s.conv h k).filter_mono along_le).mono fun n hn =>
    physical_of_slot (s.unit n) (hn.mpr hk)
  obtain ⟨i,hi⟩ := choose_along ht
  exact ⟨i,hi.mono fun _ h => h.1,
    (((atSlot_cont h k).tendsto ω).comp (s.conv.mono_left along_le)).congr'
      (hi.mono fun _ h => h.2.symm)⟩

lemma no_deletion {i : ℕ → Index} (hi : s.Nearby i) :
    ∀ᶠ n in along, ¬ (s.D n).Adj (i n).1 (i n).2 := by
  obtain ⟨R,hR⟩ := hi
  filter_upwards [hR,(s.regularity R).filter_mono along_le] with n hn hr
  exact hr.2 _ hn.1 hn.2

end Scene

end
end BLBC.Sweep.Layers

