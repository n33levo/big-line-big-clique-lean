import BLBC.Section6.Portmanteau
import BLBC.Section6.Distribution
import BLBC.Section6.LevelSets

/-!
# The product of normalized rank and uniform height in a joint limit
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set
noncomputable section

def markedLaw (A : Finset Pt) (l : Param → Pt) (x z y a b : ℝ) :=
  empirical (retain A l (Icc a b)) (mark A l x z y)

variable {A : ℕ → Finset Pt} {l : CutFamily} {P : Measure Pt} [NullSingletonClass (rho P)]
  {x z y a b : ℝ} {ε : ℕ → ℝ} {φ : ℕ → ℕ} {μ : ProbabilityMeasure (ℝ × Pt)}

theorem rank_product (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hc : ColumnRanks P x z y) (hr : Respects A l P x z y) (ht : CutLimits A l ε P x z y)
    (hs : Tendsto (fun j => (A j).card * ε j) atTop atTop) (ha : x < a) (hb : b < y)
    (hpos : 0 < diagonalLaw P x z y (Icc a b)) (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => markedLaw (A (φ n)) (l (φ n)) x z y a b) atTop (𝓝 μ)) :
    (μ : Measure (ℝ × Pt)).map rankHeight =
      (rankLaw (diagonalLaw P x z y) (Icc a b)).prod unitVolume := by
  have hf := hc.finite_diagonal
  have hp := rankLaw_prob hpos
  have hi : Icc a b ⊆ Ioo x y := Icc_subset_Ioo ha hb
  have hsize := (retain_size hn hc hr ht hs hi hpos).2
  have he := (hsize.comp hφ).eventually (eventually_gt_atTop 0)
  have hne : ∀ᶠ n in atTop, (retain (A (φ n)) (l (φ n)) (Icc a b)).Nonempty :=
    he.mono fun _ h => Finset.card_pos.mp h
  have hcount (r : ℝ) (q : ℚ) (hq : 0 < q) := (relative_count hn hc hr ht hs hi hpos r hq).comp hφ
  simp only [Function.comp_def,Rat.cast_zero,sub_zero] at hcount
  unfold markedLaw at hμ
  apply distribution
  · intro r t q hq hq' hqt
    rw [measureReal_def ((μ : Measure (ℝ × Pt)).map rankHeight),Measure.map_apply rankHeight_cont.measurable
      (measurableSet_Iic.prod measurableSet_Iic)]
    exact empirical_closed hμ hne ((isClosed_Iic.prod isClosed_Iic).preimage rankHeight_cont)
      (hcount r q hq) (hφ.eventually (level_lower hn hc hr ha hb r hq' hqt))
  · intro r t q hq _ htq
    rw [measureReal_def ((μ : Measure (ℝ × Pt)).map rankHeight),Measure.map_apply rankHeight_cont.measurable
      (measurableSet_Iio.prod measurableSet_Iio)]
    exact empirical_open hμ hne ((isOpen_Iio.prod isOpen_Iio).preimage rankHeight_cont)
      (hcount r q hq) (hφ.eventually (level_upper hn hc hr ha hb r htq))
  · intro r t
    rw [measureReal_def ((μ : Measure (ℝ × Pt)).map rankHeight),Measure.map_apply rankHeight_cont.measurable
      (measurableSet_Iio.prod measurableSet_Iio)]
    have hlim := hcount r 1 zero_lt_one
    rw [Rat.cast_one,one_mul] at hlim
    exact empirical_open hμ hne ((isOpen_Iio.prod isOpen_Iio).preimage rankHeight_cont)
      hlim (Eventually.of_forall fun _ => level_full _ _ _ _ _ _ _ _ _)

end
end BLBC.Sweep
