import BLBC.Section8.Stabilization

/-!
# Finitely many grid cells meet each bounded window
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

def grid (z : Pt) : Grid := (⌊z.1⌋,⌊z.2⌋)
def box (R : ℝ) := Finset.Icc ⌊-R-1⌋ ⌊R⌋ ×ˢ Finset.Icc ⌊-R-1⌋ ⌊R⌋

lemma in_window (z : Pt) : z ∈ window (grid z) := by
  have h (r : ℝ) : r - ⌊r⌋ ∈ Set.Ico (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le r),by linarith [Int.lt_floor_add_one r]⟩
  exact ⟨h _,h _⟩

lemma norm_coords {R : ℝ} {z : Pt} (h : ‖z‖ ≤ R) :
    z.1 ∈ Set.Icc (-R) R ∧ z.2 ∈ Set.Icc (-R) R := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at h
  exact ⟨abs_le.mp h.1,abs_le.mp h.2⟩

lemma grid_mem {z : Pt} {R : ℝ} (h : ‖z‖ ≤ R) : grid z ∈ box R := by
  have he {x : ℝ} (hx : x ∈ Set.Icc (-R) R) : ⌊x⌋ ∈ Finset.Icc ⌊-R-1⌋ ⌊R⌋ :=
    Finset.mem_Icc.mpr ⟨Int.floor_mono ((sub_le_self _ zero_le_one).trans hx.1),
      Int.floor_mono hx.2⟩
  exact mem_product.mpr ⟨he (norm_coords h).1,he (norm_coords h).2⟩

def place (h : Grid) (r : Slot) := vector h + offset r

lemma place_cont (h : Grid) : Continuous (place h) := continuous_const.add offset_cont

lemma place_mem {h : Grid} {r : Slot} {R : ℝ} (hp : ‖place h r‖ ≤ R) : h ∈ box R := by
  have he (i : ℤ) (u : UnitCoord) (hu : (i:ℝ) + (u:ℝ) ∈ Set.Icc (-R) R) :
      i ∈ Finset.Icc ⌊-R-1⌋ ⌊R⌋ := by
    have h₁ : -R-1 ≤ (i:ℝ) := by linarith [hu.1,u.property.2]
    have h₂ : (i:ℝ) ≤ R := by linarith [hu.2,u.property.1]
    exact Finset.mem_Icc.mpr ⟨by simpa using Int.floor_mono h₁,Int.le_floor.mpr h₂⟩
  exact mem_product.mpr ⟨he h.1 r.2.1.1 (norm_coords hp).1,he h.2 r.2.1.2 (norm_coords hp).2⟩

lemma place_entry {P : Finset Pt} {D : SimpleGraph Pt} {w : Pt → Pt} {h : Grid}
    {i : Index} {q : Pt} (hs : ∀ p ∈ P, p ∈ square) (hi : i ∈ cluster P h q) :
    place h (entry P D w h i q) = site P q i := by
  rw [place,(entry_data hs D w hi).1,add_sub_cancel]

variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {q : ℕ → Pt} {ω : Process}

theorem bounded_region (ht : Tendsto (fun n => raw (A n) (D n) (v n) (q n)) atTop (𝓝 ω))
    (hf : finiteLists ω) (hc : clear ω) (R : ℝ) :
    ∀ᶠ n in atTop,
      (hits (A n) (pairs (A n)) (closedBall 0 R) (q n)).card ≤
        ∑ h ∈ box R, size ω h ∧
      ∀ i ∈ pairs (A n), ‖site (A n) (q n) i‖ ≤ R → ¬ (D n).Adj i.1 i.2 := by
  have hh := (eventually_all_finset (box R)).mpr (fun h _ =>
    (size_stable ht hf h).and (clear_cell ht hf hc h))
  filter_upwards [hh] with n hn
  have hm (i : Index) (hi : i ∈ pairs (A n)) :
      i ∈ cluster (A n) (grid (site (A n) (q n) i)) (q n) :=
    mem_filter.mpr ⟨hi,in_window _⟩
  refine ⟨?_,fun i hi h => (hn _ (grid_mem h)).2 _ (hm _ hi)⟩
  have hsub : hits (A n) (pairs (A n)) (closedBall 0 R) (q n) ⊆
      (box R).biUnion (fun h => cluster (A n) h (q n)) := by
    intro i hi
    obtain ⟨hp,hq⟩ := mem_filter.mp hi
    rw [mem_closedBall,dist_zero_right] at hq
    exact mem_biUnion.mpr ⟨_,grid_mem hq,hm _ hp⟩
  exact (Finset.card_le_card hsub).trans (card_biUnion_le.trans
    (sum_le_sum fun h hi => (hn h hi).1.le))

end
end BLBC.Sweep.Local
