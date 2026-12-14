import BLBC.Section8.Packing

/-!
# Observations in the reference cell

Every finite list is locally constant in length. The sum of a
continuous test over that list is therefore continuous at all
processes with finite lists, without an a priori bound on the count.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open BoundedContinuousFunction

abbrev View := Pt × Pt × CompactMark × CompactMark

def view (ω : Process) (k : ℕ) : View :=
  (ω.1,(atSlot ω 0 k).1,(atSlot ω 0 k).2.1,(atSlot ω 0 k).2.2.1)

def observe {M : Type} [AddCommMonoid M] (F : View → M) (ω : Process) :=
  ∑ k ∈ Finset.range (size ω 0), F (view ω k)

def stops (h : Grid) (n : ℕ) := (occupied h n)ᶜ ∩ ⋂ k < n, occupied h k

lemma stops_open (h : Grid) (n : ℕ) : IsOpen (stops h n) := by
  have hc : IsClosed (occupied h n) :=
    (isClosed_discrete ({true} : Set Bool)).preimage (slot_cont h n).fst
  apply hc.isOpen_compl.inter
  simpa using isOpen_biInter_finset (s := Finset.range n) (fun k _ => occupied_open h k)

lemma stops_iff (ω : Process) (h : Grid) (n : ℕ) :
    ω ∈ stops h n ↔ (∃ k, ω ∉ occupied h k) ∧ size ω h = n := by
  simp only [stops,mem_inter_iff,mem_compl_iff,mem_iInter]
  by_cases he : ∃ k, ω ∉ occupied h k
  · simp [size,he,Nat.find_eq_iff]
  · exact iff_of_false (fun a => he ⟨n,a.1⟩) (fun a => he a.1)

lemma size_meas (h : Grid) : Measurable (fun ω => size ω h) := by
  apply measurable_to_nat
  intro y
  have he : (fun ω => size ω h) ⁻¹' {size y h} = stops h (size y h) ∪
      ((⋂ k, occupied h k) ∩ {ω : Process | 0 = size y h}) := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_union,stops_iff,mem_inter_iff,mem_iInter,
      mem_ofPred_eq]
    by_cases hu : ∃ k, ω ∉ occupied h k
    · obtain ⟨k,hk⟩ := hu
      simp [show ¬ ∀ i, ω ∈ occupied h i from fun e => hk (e k),
        show ∃ i, ω ∉ occupied h i from ⟨k,hk⟩]
    · simp [size,show ∀ i, ω ∈ occupied h i from by simpa using hu]
  rw [he]
  exact (stops_open _ _).measurableSet.union ((MeasurableSet.iInter
    fun k => (occupied_open _ k).measurableSet).inter (MeasurableSet.const _))

lemma view_cont (k : ℕ) : Continuous (fun ω => view ω k) :=
  continuous_fst.prodMk ((atSlot_cont 0 k).fst.prodMk
    ((atSlot_cont 0 k).snd.fst.prodMk (atSlot_cont 0 k).snd.snd.fst))

lemma observe_meas {M : Type} [AddCommMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M]
    {F : View → M} (hF : Measurable F) : Measurable (observe F) := by
  let g := fun z : Process × ℕ => ∑ k ∈ Finset.range z.2, F (view z.1 k)
  have hg : Measurable g := measurable_from_prod_countable_left fun n =>
    Finset.measurable_fun_sum (Finset.range n) fun k _ => hF.comp (view_cont k).measurable
  exact hg.comp (measurable_id.prodMk (size_meas 0))

lemma observe_cont {ω : Process} (hw : finiteLists ω) {F : View → ℝ} (hF : Continuous F) :
    ContinuousAt (observe F) ω := by
  have hs := (stops_open 0 _).eventually_mem ((stops_iff ω 0 _).mpr ⟨hw _,rfl⟩)
  apply (continuous_finsetSum (Finset.range (size ω 0))
    (fun k _ => hF.comp (view_cont k))).continuousAt.congr
  filter_upwards [hs] with y hy
  rw [observe,((stops_iff _ _ _).mp hy).2]
  rfl

lemma observe_raw {P : Finset Pt} (hs : ∀ p ∈ P, p ∈ square)
    (D : SimpleGraph Pt) (w : Pt → Pt) (q : Pt) {M : Type} [AddCommMonoid M] (F : View → M) :
    observe F (raw P D w q) = ∑ i ∈ cluster P 0 q,
      F (q,site P q i,pack i.1 (w i.1),pack i.2 (w i.2)) :=
  cell_sum hs D w q 0 (fun z => F (q,z.1,z.2.1,z.2.2.1))

end
end BLBC.Sweep.Local

