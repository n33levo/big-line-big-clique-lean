import BLBC.Section8.Space

/-!
# Encoding the physical marks in the local process
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

def vector (h : Grid) : Pt := (h.1,h.2)
def unitCell : Set Pt := Set.Ico 0 1 ×ˢ Set.Ico 0 1
def window (h : Grid) := (fun z => z - vector h) ⁻¹' unitCell
def cluster (P : Finset Pt) (h : Grid) (q : Pt) := hits P (pairs P) (window h) q

def entry (P : Finset Pt) (D : SimpleGraph Pt) (w : Pt → Pt) (h : Grid) (i : Index) (q : Pt) :
    Slot :=
  let z := site P q i - vector h
  (true,(unitCoord z.1,unitCoord z.2),pack i.1 (w i.1),pack i.2 (w i.2),
    decide (i ∈ hidden P),unitCoord (middle P i).1,decide (i ∈ deletions P D))

def readSlot (P : Finset Pt) (D : SimpleGraph Pt) (w : Pt → Pt) (h : Grid) (k : ℕ)
    (S : Finset Index) (q : Pt) : Slot :=
  match S.toList[k]? with
  | none => padding
  | some i => entry P D w h i q

def records (P : Finset Pt) (D : SimpleGraph Pt) (w : Pt → Pt) (q : Pt) : Records :=
  fun h k => readSlot P D w h k (cluster P h q) q

variable {P : Finset Pt} {S : Finset Index} {D : SimpleGraph Pt}
  {w : Pt → Pt} {h : Grid} {k : ℕ} {q : Pt} {i : Index}

lemma window_meas (h : Grid) : MeasurableSet (window h) :=
  (measurableSet_Ico.prod measurableSet_Ico).preimage (by fun_prop)

lemma cluster_mem : i ∈ cluster P h q ↔ i ∈ pairs P ∧ site P q i - vector h ∈ unitCell :=
  mem_filter

lemma entry_cont (P : Finset Pt) (D : SimpleGraph Pt) (w : Pt → Pt) (h : Grid) (i : Index) :
    Continuous (entry P D w h i) := by
  have h₁ : Continuous (fun q => site P q i - vector h) :=
    (zoom_cont _ _).sub continuous_const
  exact continuous_const.prodMk (((unitCoord_cont.comp h₁.fst).prodMk
    (unitCoord_cont.comp h₁.snd)).prodMk continuous_const)

lemma read_cont (P : Finset Pt) (D : SimpleGraph Pt) (w : Pt → Pt) (h : Grid)
    (k : ℕ) (S : Finset Index) : Continuous (readSlot P D w h k S) := by
  unfold readSlot
  cases S.toList[k]? with
  | none => exact continuous_const
  | some i => exact entry_cont _ _ _ _ _

lemma cluster_meas (hS : S ⊆ pairs P) (h : Grid) :
    MeasurableSet {q | cluster P h q = S} := by
  let U (i : Index) := {q | site P q i ∈ window h}
  have hu (i) : MeasurableSet (U i) := (window_meas h).preimage (zoom_cont _ _).measurable
  have he : {q | cluster P h q = S} =
      ⋂ i ∈ pairs P, if i ∈ S then U i else (U i)ᶜ := by
    ext q
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro hq i hi
      have hmem : i ∈ S ↔ q ∈ U i := by
        rw [← hq,cluster,hits,mem_filter,and_iff_right hi]
        rfl
      split
      · exact hmem.mp ‹_›
      · exact fun h => ‹i ∉ S› (hmem.mpr h)
    · intro hq
      ext i
      by_cases hi : i ∈ pairs P
      · specialize hq i hi
        rw [cluster,hits,mem_filter,and_iff_right hi]
        by_cases hs : i ∈ S
        · rw [ite_eq_left hs] at hq
          exact iff_of_true hq hs
        · rw [ite_eq_right hs] at hq
          exact iff_of_false hq hs
      · exact iff_of_false (fun hm => hi (cluster_mem.mp hm).1) (fun hm => hi (hS hm))
  rw [he]
  exact MeasurableSet.biInter (pairs P).countable_toSet fun i _ => by
    split <;> first | exact hu _ | exact (hu _).compl

lemma records_meas (P : Finset Pt) (D : SimpleGraph Pt) (w : Pt → Pt) :
    Measurable (records P D w) := by
  apply Measurable.of_eval
  intro h
  apply Measurable.of_eval
  intro k V hv
  have he : {q | records P D w q h k ∈ V} = ⋃ S ∈ (pairs P).powerset,
      {q | cluster P h q = S} ∩ readSlot P D w h k S ⁻¹' V := by
    ext q
    simp only [Set.mem_iUnion,mem_inter_iff,mem_ofPred_eq,Set.mem_preimage,Finset.mem_powerset]
    exact ⟨fun hm => ⟨_,filter_subset _ _,rfl,hm⟩,by rintro ⟨_,_,rfl,hm⟩; exact hm⟩
  change MeasurableSet {q | records P D w q h k ∈ V}
  rw [he]
  exact MeasurableSet.biUnion (pairs P).powerset.countable_toSet
    (fun S hS => (cluster_meas (Finset.mem_powerset.mp hS) h).inter
      (hv.preimage (read_cont P D w h k S).measurable))

end
end BLBC.Sweep.Local
