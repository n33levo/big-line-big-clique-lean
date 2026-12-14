import BLBC.Section8.Realization

/-!
# Recovering the exact pairs carried by a finite record
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

def occupied (h : Grid) (k : ℕ) : Set Process := {ω | (ω.2.1 h k).1 = true}
def removed (h : Grid) (k : ℕ) : Set Process := {ω | deleted (ω.2.1 h k) = true}

variable {P : Finset Pt} {D : SimpleGraph Pt} {w : Pt → Pt} {h : Grid}
  {k : ℕ} {q : Pt} {i : Index}

lemma slot_cont (h : Grid) (k : ℕ) : Continuous (fun ω : Process => ω.2.1 h k) :=
  (continuous_apply k).comp ((continuous_apply h).comp continuous_snd.fst)

lemma occupied_open (h : Grid) (k : ℕ) : IsOpen (occupied h k) :=
  (isOpen_discrete ({true} : Set Bool)).preimage (slot_cont h k).fst

lemma removed_open (h : Grid) (k : ℕ) : IsOpen (removed h k) :=
  (isOpen_discrete ({true} : Set Bool)).preimage (deleted_cont.comp (slot_cont h k))

lemma occupied_iff :
    raw P D w q ∈ occupied h k ↔ k < (cluster P h q).card := by
  change (readSlot P D w h k (cluster P h q) q).1 = true ↔ _
  rw [← Finset.length_toList]
  unfold readSlot
  by_cases hk : k < (cluster P h q).toList.length
  · rw [List.getElem?_eq_getElem hk]
    exact iff_of_true rfl hk
  · rw [List.getElem?_eq_none_iff.mpr (not_lt.mp hk)]
    exact iff_of_false Bool.false_ne_true hk

lemma slot_of_mem (D : SimpleGraph Pt) (w : Pt → Pt) (hi : i ∈ cluster P h q) :
    ∃ k, records P D w q h k = entry P D w h i q := by
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp (Finset.mem_toList.mpr hi)
  exact ⟨k,by rw [records,readSlot,hk]⟩

lemma mem_of_slot (hk : raw P D w q ∈ occupied h k) :
    ∃ i ∈ cluster P h q, records P D w q h k = entry P D w h i q := by
  have h₀ := occupied_iff.mp hk
  rw [← Finset.length_toList] at h₀
  exact ⟨_,Finset.mem_toList.mp (List.getElem_mem h₀),by
    rw [records,readSlot,List.getElem?_eq_getElem h₀]⟩

lemma removed_witness (hk : raw P D w q ∈ removed h k) :
    (hits P (deletions P D) (window h) q).Nonempty := by
  change deleted (readSlot P D w h k (cluster P h q) q) = true at hk
  unfold readSlot at hk
  cases he : (cluster P h q).toList[k]? with
  | none =>
    rw [he] at hk
    exact (Bool.false_ne_true hk).elim
  | some i =>
    rw [he] at hk
    have hm : i ∈ cluster P h q := Finset.mem_toList.mp (List.mem_iff_getElem?.mpr ⟨k,he⟩)
    have hd : i ∈ deletions P D := of_decide_eq_true hk
    exact ⟨i,mem_filter.mpr ⟨hd,(mem_filter.mp hm).2⟩⟩

lemma entry_data (hs : ∀ p ∈ P, p ∈ square) (D : SimpleGraph Pt) (w : Pt → Pt)
    (hi : i ∈ cluster P h q) :
    offset (entry P D w h i q) = site P q i - vector h ∧
    unpack (first (entry P D w h i q)) = (i.1.1,w i.1) ∧
    unpack (last (entry P D w h i q)) = (i.2.1,w i.2) ∧
    (blocked (entry P D w h i q) = true ↔ i ∈ hidden P) ∧
    (i ∈ hidden P → blockerX (entry P D w h i q) = (middle P i).1) ∧
    (deleted (entry P D w h i q) = true ↔ D.Adj i.1 i.2) := by
  obtain ⟨hp,hz⟩ := cluster_mem.mp hi
  obtain ⟨hi,hj,_⟩ := mem_pairs.mp hp
  refine ⟨Prod.ext (clip_eq (Ico_subset_Icc_self hz.1)) (clip_eq (Ico_subset_Icc_self hz.2)),
    unpack_pack (hs _ hi) _,unpack_pack (hs _ hj) _,decide_eq_true_iff,?_,?_⟩
  · exact fun hu => clip_eq (hs _ (middle_spec hu).1).1
  · simp [deleted,entry,deletions,hp]

lemma window_volume (h : Grid) : volume (window h) = 1 := by
  let _ : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  simp only [window,sub_eq_add_neg,measure_preimage_add_right]
  simp [unitCell,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico]

end
end BLBC.Sweep.Local
