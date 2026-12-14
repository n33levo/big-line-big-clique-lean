import BLBC.Section8.Finite

/-!
# Stabilization of cell counts under pointwise realization
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

def size (ω : Process) (h : Grid) : ℕ :=
  if hp : ∃ k, ω ∉ occupied h k then Nat.find hp else 0

def validLists (ω : Process) := ∀ h k, ω ∈ occupied h k ↔ k < size ω h
def clear (ω : Process) := ∀ h k, ω ∉ removed h k
def finiteLists (ω : Process) := ∀ h, ∃ k, ω ∉ occupied h k

variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {q : ℕ → Pt} {ω : Process} {h : Grid} {k : ℕ} {u : ℕ → Process}

lemma occupied_stable (ht : Tendsto u atTop (𝓝 ω)) (h : Grid) (k : ℕ) :
    ∀ᶠ n in atTop, u n ∈ occupied h k ↔ ω ∈ occupied h k := by
  have hb := ((slot_cont h k).fst.tendsto ω).comp ht
  rw [nhds_discrete,tendsto_pure] at hb
  exact hb.mono fun _ h => iff_of_eq (congrArg (· = true) h)

lemma removed_stable (ht : Tendsto u atTop (𝓝 ω)) (h : Grid) (k : ℕ) :
    ∀ᶠ n in atTop, u n ∈ removed h k ↔ ω ∈ removed h k := by
  have hb := ((deleted_cont.comp (slot_cont h k)).tendsto ω).comp ht
  rw [nhds_discrete,tendsto_pure] at hb
  exact hb.mono fun _ h => iff_of_eq (congrArg (· = true) h)

lemma size_stable (ht : Tendsto (fun n => raw (A n) (D n) (v n) (q n)) atTop (𝓝 ω))
    (hf : finiteLists ω) (h : Grid) :
    ∀ᶠ n in atTop, (cluster (A n) h (q n)).card = size ω h := by
  have he := hf h
  have hn : ω ∉ occupied h (size ω h) := by rw [size,dite_eq_left he]; exact Nat.find_spec he
  have hp : ∀ k < size ω h, ω ∈ occupied h k := by
    rw [size,dite_eq_left he]
    exact fun k hk => not_not.mp (Nat.find_min he hk)
  have hall : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (size ω h),
      raw (A n) (D n) (v n) (q n) ∈ occupied h k :=
    (eventually_all_finset _).mpr fun k hk => (occupied_stable ht h k).mono
      fun _ h' => h'.mpr (hp _ (mem_range.mp hk))
  filter_upwards [occupied_stable ht h (size ω h),hall] with n hu ha
  refine le_antisymm (le_of_not_gt (fun e => hn (hu.mp (occupied_iff.mpr e)))) ?_
  by_contra! hlt
  exact (lt_irrefl _ (occupied_iff.mp (ha _ (mem_range.mpr hlt))))

theorem valid_of_limit (ht : Tendsto (fun n => raw (A n) (D n) (v n) (q n)) atTop (𝓝 ω))
    (hf : finiteLists ω) : validLists ω := by
  intro h k
  obtain ⟨n,h₁,h₂⟩ := ((occupied_stable ht h k).and (size_stable ht hf h)).exists
  rw [← h₁,occupied_iff,h₂]

theorem clear_cell (ht : Tendsto (fun n => raw (A n) (D n) (v n) (q n)) atTop (𝓝 ω))
    (hf : finiteLists ω) (hc : clear ω) (h : Grid) :
    ∀ᶠ n in atTop, ∀ i ∈ cluster (A n) h (q n), ¬ (D n).Adj i.1 i.2 := by
  have hall : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (size ω h),
      raw (A n) (D n) (v n) (q n) ∉ removed h k :=
    (eventually_all_finset _).mpr fun k _ => (removed_stable ht h k).mono
      fun _ h' => mt h'.mp (hc h k)
  filter_upwards [size_stable ht hf h,hall] with n hs ha i hi hd
  obtain ⟨k,hk⟩ := slot_of_mem (D n) (v n) hi
  have hm : raw (A n) (D n) (v n) (q n) ∈ occupied h k := by
    change (records _ _ _ _ _ _).1 = true
    rw [hk]
    rfl
  apply ha k (mem_range.mpr ((occupied_iff.mp hm).trans_eq hs))
  change deleted (records _ _ _ _ _ _) = true
  rw [hk]
  have hu : i ∈ deletions (A n) (D n) := mem_filter.mpr ⟨(cluster_mem.mp hi).1,hd⟩
  exact decide_eq_true hu

lemma signal_convergence (ht : Tendsto (fun n => raw (A n) (D n) (v n) (q n)) atTop (𝓝 ω))
    (i : Test) (K : Set Pt) (hc : IsCompact K) :
    TendstoUniformlyOn (fun n => (signals (A n) (q n) i).val) (ω.2.2 i).val atTop K := by
  have he := (continuous_subtype_val.tendsto _).comp (ht.snd_nhds.snd_nhds.apply_nhds i)
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp he K hc

end
end BLBC.Sweep.Local
