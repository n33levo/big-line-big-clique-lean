import BLBC.Section9.Neighborhood

/-!
# Finite choices along one ultrafilter and physical marks of occupied slots
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

abbrev limitFilter := Ultrafilter.of (atTop : Filter ℕ)
abbrev along : Filter ℕ := (limitFilter : Filter ℕ)

lemma along_le : along ≤ atTop := Ultrafilter.of_le _

lemma choose_along {α : Type*} [Nonempty α] {p : ℕ → α → Prop}
    (h : ∀ᶠ n in along, ∃ a, p n a) : ∃ f : ℕ → α, ∀ᶠ n in along, p n (f n) := by
  refine ⟨fun n => if e : ∃ a, p n a then e.choose else Classical.arbitrary _,?_⟩
  filter_upwards [h] with n hn
  rw [dite_eq_left hn]
  exact hn.choose_spec

lemma compact_along {α : Type*} [TopologicalSpace α] {s : Set α} (hs : IsCompact s)
    {f : ℕ → α} (hf : ∀ᶠ n in along, f n ∈ s) :
    ∃ a ∈ s, Tendsto f along (𝓝 a) :=
  hs.ultrafilter_le_nhds (limitFilter.map f) (le_principal_iff.mpr hf)

lemma either_along (p : ℕ → Prop) :
    (∀ᶠ n in along, p n) ∨ (∀ᶠ n in along, ¬ p n) :=
  Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => Classical.em _)

variable {P : Finset Pt} {D : SimpleGraph Pt} {v : Pt → Pt} {q : Pt} {i : Index}
  {h : Grid} {k : ℕ}

lemma slot_of_cluster (hs : ∀ p ∈ P, p ∈ square) (D : SimpleGraph Pt) (v : Pt → Pt)
    (hi : i ∈ cluster P h q) :
    ∃ k < (cluster P h q).card, atSlot (raw P D v q) h k = physical P D v q i := by
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp (Finset.mem_toList.mpr hi)
  obtain ⟨h₁,_⟩ := List.getElem?_eq_some_iff.mp hk
  rw [Finset.length_toList] at h₁
  refine ⟨k,h₁,?_⟩
  change datum h (readSlot P D v h k (cluster P h q) q) = _
  rw [readSlot,hk]
  exact datum_entry hs hi

lemma physical_of_slot (hs : ∀ p ∈ P, p ∈ square) (hk : raw P D v q ∈ occupied h k) :
    ∃ i ∈ pairs P, physical P D v q i = atSlot (raw P D v q) h k := by
  obtain ⟨i,hi,he⟩ := mem_of_slot hk
  refine ⟨i,(cluster_iff.mp hi).1,?_⟩
  change _ = datum h (records P D v q h k)
  rw [he,datum_entry hs hi]

lemma unpack_cont {b : CompactMark} (hb : ordinary b) : ContinuousAt unpack b :=
  (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk
    (((EReal.tendsto_toReal hb.2.1 hb.1).comp continuous_snd.fst.continuousAt).prodMk_nhds
     ((EReal.tendsto_toReal hb.2.2.2 hb.2.2.1).comp continuous_snd.snd.continuousAt))

end
end BLBC.Sweep.Layers

