import BLBC.Section8.SquareLimit

/-!
# Exact compatibility of the microscopic and macroscopic grids

On a factorial scale each cell of a fixed rational grid is eventually
an exact union of integer cells. Half-open boundaries make the
membership identities valid without exceptional points.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

def smallCell (d : ℕ) (g : Grid) := (fun z : Pt => (denom d:ℝ) • z) ⁻¹' window g

def cellIndex (d : ℕ) (z : Pt) := grid ((denom d:ℝ) • z)

def address (k : ℕ) (g : Grid) (p : ℕ × ℕ) : Grid := k • g + ((p.1:ℤ),(p.2:ℤ))

def blockSites (k : ℕ) (g : Grid) := (indices k).image (address k g)

def shrink (n : ℕ) (z : Marked) : Marked := ((n:ℝ)⁻¹ • z.1,z.2)

lemma shrink_cont (n : ℕ) : Continuous (shrink n) := by unfold shrink; fun_prop

lemma smallCell_iff {d : ℕ} {g : Grid} {z : Pt} :
    z ∈ smallCell d g ↔ cellIndex d z = g := window_iff

lemma smallCell_meas (d : ℕ) (g : Grid) : MeasurableSet (smallCell d g) :=
  (window_meas g).preimage (by fun_prop)

lemma smallCell_volume (d : ℕ) (g : Grid) :
    volume (smallCell d g) = ((denom d:ℝ≥0∞)^2)⁻¹ := by
  let _ : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hd : (0:ℝ) < denom d := Nat.cast_pos.mpr (denom_pos d)
  have hr : Module.finrank ℝ Pt = 2 := by simp [Pt,Module.finrank_prod]
  rw [smallCell,Measure.addHaar_preimage_smul _ hd.ne',hr,abs_of_pos (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast,window_volume,mul_one]

lemma address_inj (k : ℕ) (g : Grid) : Function.Injective (address k g) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  simpa [address] using h

lemma floor_block {k : ℕ} (hk : 0 < k) (x : ℝ) (j : ℤ) :
    ⌊(k:ℝ)⁻¹ * x⌋ = j ↔ ∃ a : ℕ, a < k ∧ (k:ℤ) * j + a = ⌊x⌋ := by
  have hk' : (0:ℝ) < k := by positivity
  have he : ⌊(k:ℝ)⁻¹ * x⌋ = j ↔ (k:ℤ)*j ≤ ⌊x⌋ ∧ ⌊x⌋ < (k:ℤ)*j + k := by
    rw [Int.floor_eq_iff,Int.le_floor,Int.floor_lt,le_inv_mul_iff₀ hk',inv_mul_lt_iff₀ hk']
    push_cast
    rw [mul_add,mul_one]
  rw [he]
  constructor
  · intro h
    exact ⟨(⌊x⌋ - (k:ℤ)*j).toNat,by omega,by omega⟩
  · rintro ⟨a,ha,he⟩
    omega

lemma grid_block {k : ℕ} (hk : 0 < k) (z : Pt) (g : Grid) :
    grid ((k:ℝ)⁻¹ • z) = g ↔ grid z ∈ blockSites k g := by
  change (⌊(k:ℝ)⁻¹ * z.1⌋,⌊(k:ℝ)⁻¹ * z.2⌋) = (g.1,g.2) ↔ _
  rw [Prod.mk.injEq,floor_block hk,floor_block hk,blockSites,Finset.mem_image]
  constructor
  · rintro ⟨⟨a,ha,he⟩,⟨b,hb,hf⟩⟩
    exact ⟨(a,b),Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha,Finset.mem_range.mpr hb⟩,
      by simpa [address,grid,Prod.ext_iff] using And.intro he hf⟩
  · rintro ⟨⟨a,b⟩,h,hg⟩
    simp only [indices,Finset.mem_product,Finset.mem_range] at h
    simp [address,grid,Prod.ext_iff] at hg
    exact ⟨⟨a,h.1,hg.1⟩,⟨b,h.2,hg.2⟩⟩

lemma scaled_cell {d n : ℕ} (h : denom d ≤ n) (g : Grid) (z : Marked) :
    (shrink n.factorial z).1 ∈ smallCell d g ↔ grid z.1 ∈ blockSites (width d n) g := by
  have hw : 0 < width d n := Nat.div_pos (Nat.le_trans h n.self_le_factorial) (denom_pos _)
  have hd : (denom d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (denom_pos d).ne'
  rw [smallCell_iff,cellIndex,shrink,← width_mul h]
  simp only [Nat.cast_mul,mul_inv,mul_smul,smul_inv_smul₀ hd]
  exact grid_block hw _ _

end
end BLBC.Sweep.Local

