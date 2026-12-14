import BLBC.Section9.Sampling

/-!
# Transferring the separator sign to an occupied mark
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

def takeMark (e : Bool) (d : Details) := if e then d.2.1 else d.1
def takeLabel (e : Bool) (p : Index) := if e then p.2 else p.1

lemma takeMark_cont (e : Bool) : Continuous (takeMark e) := by
  cases e
  · exact continuous_fst
  · exact continuous_snd.fst

lemma slots_ordinary {h : Grid} {k : ℕ} (hp : properMarks ξ ω)
    (hk : ω ∈ occupied h k) (e : Bool) : ordinary (takeMark e (atSlot ω h k).2) := by
  obtain ⟨h₁,h₂,_⟩ := proper_endpoints hp hk
  cases e
  · exact h₁
  · exact h₂

lemma takeLabel_mem {p : Index} {P : Finset Pt} (hp : p ∈ pairs P) (e : Bool) :
    takeLabel e p ∈ P ∧ (takeLabel e p = p.1 ∨ takeLabel e p = p.2) := by
  obtain ⟨h₁,h₂,_⟩ := mem_pairs.mp hp
  cases e
  · exact ⟨h₁,Or.inl rfl⟩
  · exact ⟨h₂,Or.inr rfl⟩

def Correct (s : Scene ξ ω φ) (l r : ℝ) (b : Bool) (E : Set Pt) (k : ℕ) :=
  ∀ᶠ n in along, ∀ p ∈ pairs (s.P n), s.tag k n p ∈ E →
      ∀ i, (i = p.1 ∨ i = p.2) → i.1 ∈ Icc l r →
        i ∈ s.slab l r k n ∧ 0 < orient b (offsetY (s.base n) i)

lemma sign_on_slot {E : Set Pt} (hE : IsOpen E) {k : ℕ} {z : Pt3} {b : Bool}
    (hz : Separates s l r k z) (hh : Correct s l r b E k)
    {a : Grid} {t : ℕ} (ho : ω ∈ occupied a t)
    (he : ((φ k).factorial:ℝ)⁻¹ • (atSlot ω a t).1 ∈ E)
    (e : Bool) (hx : (unpack (takeMark e (atSlot ω a t).2)).1 ∈ Ioo l r) :
    0 ≤ orient b (signAt ξ ω z (unpack (takeMark e (atSlot ω a t).2))) := by
  obtain ⟨p,hp,ht⟩ := s.slot_approx ho
  have hy : Tendsto (fun n => s.endpoint n (takeLabel e (p n))) along
      (𝓝 (unpack (takeMark e (atSlot ω a t).2))) := by
    obtain ⟨h₁,h₂⟩ := s.endpoint_limit hp ht (slots_ordinary s.proper ho false) (slots_ordinary s.proper ho true)
    cases e
    · exact h₁
    · exact h₂
  have hu : Tendsto (fun n => s.tag k n (p n)) along
      (𝓝 (((φ k).factorial:ℝ)⁻¹ • (atSlot ω a t).1)) :=
    tendsto_const_nhds.smul ht.fst_nhds
  refine hz b _ _ ?_ hy
  filter_upwards [hp,hh,hu.eventually (hE.mem_nhds he),hy.fst_nhds.eventually (isOpen_Ioo.mem_nhds hx)]
    with n hn h htag hin
  exact h _ hn htag _ (takeLabel_mem hn e).2 (Ioo_subset_Icc_self hin)

end
end BLBC.Sweep.Layers

