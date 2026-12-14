import BLBC.Section8.Subgrid
import BLBC.Section8.Every

/-!
# Mark distributions on half-open mesh cells

Proper placement rules out any discrepancy between a slot's cell
and the cell of its recorded position. No boundary averaging is needed.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


def scaled (ω : Process) (n : ℕ) : Measure Marked :=
  ((n:ℝ≥0∞)^2)⁻¹ • (counting ω).map (shrink n)

def patch (d : ℕ) (g : Grid) : Set Marked := smallCell d g ×ˢ Set.univ

def slice (d : ℕ) (g : Grid) (μ : Measure Marked) :=
  (μ.restrict (patch d g)).map Prod.snd

lemma patch_meas (d : ℕ) (g : Grid) : MeasurableSet (patch d g) :=
  (smallCell_meas d g).prod MeasurableSet.univ

lemma patch_iff {d : ℕ} {g : Grid} {z : Marked} :
    z ∈ patch d g ↔ cellIndex d z.1 = g := by
  simp [patch,smallCell_iff]

lemma detail_shift (ω : Process) (h : Grid) (k : ℕ) :
    detail (shift h ω) k = (atSlot ω h k).2 := by
  simp [detail,shift,atSlot,datum,shiftRecords]

variable {ω : Process} {ξ : Measure ℝ} {n d : ℕ}

lemma slot_grid (hp : properMarks ξ ω) {h : Grid} {k : ℕ} (hk : ω ∈ occupied h k) :
    grid (atSlot ω h k).1 = h := by
  apply window_iff.mp
  change vector h + offset (ω.2.1 h k) - vector h ∈ unitCell
  rw [add_sub_cancel_left]
  exact (hp h k hk).1

lemma cell_count (hw : validLists ω) (hp : properMarks ξ ω) (S : Finset Grid)
    (F : Details → ℝ≥0∞) :
    (∫⁻ z, (if grid z.1 ∈ S then F z.2 else 0) ∂counting ω) =
      ∑ h ∈ S, readCell F (shift h ω) := by
  have he (h : Grid) :
      (∫⁻ z, (if grid z.1 ∈ S then F z.2 else 0) ∂Measure.sum (contribution ω h)) =
        if h ∈ S then readCell F (shift h ω) else 0 := by
    rw [lintegral_sum_measure,tsum_eq_sum (s := Finset.range (size ω h))]
    · rw [readCell,size_shift]
      split
      · rename_i hh
        refine sum_congr rfl fun k hk => ?_
        have ho := (hw h k).mpr (Finset.mem_range.mp hk)
        rw [contribution,ite_eq_left ho,lintegral_dirac,slot_grid hp ho,detail_shift,ite_eq_left hh]
      · rename_i hh
        refine Finset.sum_eq_zero fun k hk => ?_
        have ho := (hw h k).mpr (Finset.mem_range.mp hk)
        rw [contribution,ite_eq_left ho,lintegral_dirac,slot_grid hp ho,ite_eq_right hh]
    · intro k hk
      rw [contribution,ite_eq_right (mt (hw h k).mp (mt Finset.mem_range.mpr hk)),lintegral_zero_measure]
  rw [counting,lintegral_sum_measure]
  simp_rw [he]
  rw [tsum_eq_sum (s := S) (fun h hh => ite_eq_right hh)]
  exact sum_congr rfl fun _ hh => ite_eq_left hh

theorem slice_scaled (hw : validLists ω) (hp : properMarks ξ ω) (h : denom d ≤ n) (g : Grid) :
    slice d g (scaled ω n.factorial) =
      ((denom d:ℝ≥0∞)^2)⁻¹ • (squareSample ω d g n : Measure Details) := by
  have hw' : 0 < width d n := Nat.div_pos (Nat.le_trans h n.self_le_factorial) (denom_pos _)
  ext S hs
  let F := S.indicator fun _ => (1 : ℝ≥0∞)
  have hf : Measurable F := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs]
  change (∫⁻ x, F x ∂slice d g (scaled ω n.factorial)) = ∫⁻ x, F x ∂_
  rw [slice,lintegral_map hf measurable_snd,← lintegral_indicator (patch_meas d g),
    scaled,lintegral_smul_measure,smul_eq_mul,
    lintegral_map ((show Measurable (fun z : Marked => F z.2) from hf.comp measurable_snd).indicator (patch_meas d g)) (shrink_cont _).measurable,
    lintegral_smul_measure,smul_eq_mul,squareSample,batch_lintegral ω _ hw' hf]
  have he (z : Marked) : (patch d g).indicator (fun z => F z.2) (shrink n.factorial z) =
      if grid z.1 ∈ blockSites (width d n) g then F z.2 else 0 := by
    simp [Set.indicator,patch,scaled_cell h,show (shrink n.factorial z).2 = z.2 from rfl]
  simp_rw [he]
  rw [cell_count hw hp,blockSites,Finset.sum_image (address_inj _ _).injOn,← width_mul h,
    Nat.cast_mul,mul_pow,ENNReal.mul_inv (by simp [denom]) (by simp),mul_assoc]
  rfl

lemma slice_prod (ν : Measure Details) [IsFiniteMeasure ν] (d : ℕ) (g : Grid) :
    slice d g (volume.prod ν) = ((denom d:ℝ≥0∞)^2)⁻¹ • ν := by
  ext S hs
  rw [slice,Measure.map_apply measurable_snd hs,Measure.restrict_apply (measurable_snd hs)]
  have e : Prod.snd ⁻¹' S ∩ patch d g = smallCell d g ×ˢ S := by
    ext
    simp [patch,and_comm]
  rw [e,Measure.prod_prod,smallCell_volume,smul_apply,smul_eq_mul]

end
end BLBC.Sweep.Local

