import BLBC.Section8.Vague

/-!
# Equality between the coded and physical finite point processes
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

def physical (P : Finset Pt) (D : SimpleGraph Pt) (w : Pt → Pt) (q : Pt) (i : Index) : Marked :=
  (site P q i,pack i.1 (w i.1),pack i.2 (w i.2),decide (i ∈ hidden P),
    unitCoord (middle P i).1,decide (i ∈ deletions P D))

variable {P : Finset Pt} {D : SimpleGraph Pt} {w : Pt → Pt} {h : Grid}
  {i : Index} {q : Pt} {z : Pt}

lemma window_iff : z ∈ window h ↔ grid z = h := by
  have he {x : ℝ} {j : ℤ} : x-j ∈ Set.Ico (0:ℝ) 1 ↔ ⌊x⌋ = j := by
    rw [Int.floor_eq_iff,Set.mem_Ico,sub_nonneg,sub_lt_iff_lt_add']
  rw [grid,Prod.mk.injEq]
  exact and_congr he he

lemma cluster_iff : i ∈ cluster P h q ↔ i ∈ pairs P ∧ grid (site P q i) = h := by
  rw [cluster,hits,mem_filter,window_iff]

lemma datum_entry (hs : ∀ p ∈ P, p ∈ square) (hi : i ∈ cluster P h q) :
    datum h (entry P D w h i q) = physical P D w q i :=
  Prod.ext (place_entry hs hi) rfl

lemma cell_sum {M : Type} [AddCommMonoid M] (hs : ∀ p ∈ P, p ∈ square)
    (D : SimpleGraph Pt) (w : Pt → Pt) (q : Pt) (h : Grid) (F : Marked → M) :
    (∑ k ∈ Finset.range (size (raw P D w q) h), F (atSlot (raw P D w q) h k)) =
      ∑ i ∈ cluster P h q, F (physical P D w q i) := by
  let S := cluster P h q
  rw [size_raw,← Finset.length_toList]
  refine sum_bij (fun k hk => S.toList[k]'(Finset.mem_range.mp hk)) ?_ ?_ ?_ ?_
  · exact fun _ hk => Finset.mem_toList.mp (List.getElem_mem (Finset.mem_range.mp hk))
  · exact fun _ _ _ _ he => S.nodup_toList.getElem_inj_iff.mp he
  · intro i hi
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp (Finset.mem_toList.mpr hi)
    obtain ⟨h₁,h₂⟩ := List.getElem?_eq_some_iff.mp hk
    exact ⟨k,Finset.mem_range.mpr h₁,h₂⟩
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    change F (datum h (readSlot P D w h k S q)) = _
    rw [readSlot,List.getElem?_eq_getElem hk']
    exact congrArg F (datum_entry hs (Finset.mem_toList.mp (List.getElem_mem hk')))

lemma collapse_cells {M : Type} [AddCommMonoid M] (P : Finset Pt) (q : Pt)
    (F : Index → M) {R : ℝ} (hs : ∀ i, R < ‖site P q i‖ → F i = 0) :
    (∑ h ∈ box R, ∑ i ∈ cluster P h q, F i) = ∑ i ∈ pairs P, F i := by
  have he (h : Grid) : cluster P h q = (pairs P).filter (fun i => grid (site P q i) = h) := by
    ext i
    rw [cluster_iff,mem_filter]
  simp_rw [he,sum_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hh : grid (site P q i) ∈ box R
  · rw [sum_eq_single_of_mem _ hh]
    · exact ite_eq_left rfl
    exact fun _ _ hn => ite_eq_right (Ne.symm hn)
  · simp [hs i (lt_of_not_ge fun h => hh (grid_mem h))]

theorem physical_sum (hs : ∀ p ∈ P, p ∈ square) (D : SimpleGraph Pt) (w : Pt → Pt)
    (q : Pt) {F : Marked → ℝ} (hf : Continuous F) (hc : HasCompactSupport F) :
    (∫ z, F z ∂counting (raw P D w q)) = ∑ i ∈ pairs P, F (physical P D w q i) := by
  obtain ⟨R,hR⟩ := spatial_bound hc
  rw [integral_box (valid_raw _ _ _ _) hf hc hR]
  simp_rw [cell_sum hs D w q _ F]
  exact collapse_cells P q _ (fun i h => hR _ h)

theorem physical_lintegral (hs : ∀ p ∈ P, p ∈ square) (D : SimpleGraph Pt) (w : Pt → Pt)
    (q : Pt) {F : Marked → ℝ≥0∞} {R : ℝ} (hR : ∀ z, R < ‖z.1‖ → F z = 0) :
    (∫⁻ z, F z ∂counting (raw P D w q)) = ∑ i ∈ pairs P, F (physical P D w q i) := by
  rw [lintegral_on (valid_raw _ _ _ _) hR]
  simp_rw [cell_sum hs D w q _ F]
  exact collapse_cells P q _ (fun i h => hR _ h)

end
end BLBC.Sweep.Local
