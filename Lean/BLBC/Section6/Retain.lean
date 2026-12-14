import BLBC.Section6.Band

/-!
# The closed rank interval and size of the retained set
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section

def retain (A : Finset Pt) (l : Param → Pt) (I : Set ℝ) := band A l I 0 1

def rankLaw (ν : Measure ℝ) (I : Set ℝ) : Measure ℝ := (ν I)⁻¹ • ν.restrict I

lemma rankLaw_prob {ν : Measure ℝ} [IsFiniteMeasure ν] {I : Set ℝ} (hI : 0 < ν I) :
    IsProbabilityMeasure (rankLaw ν I) := by
  constructor
  simp [rankLaw,ENNReal.inv_mul_cancel hI.ne' (measure_ne_top ν I)]

lemma rankLaw_real {ν : Measure ℝ} {I K : Set ℝ} (hK : MeasurableSet K) :
    (rankLaw ν I).real K = ν.real (K ∩ I) / ν.real I := by
  rw [measureReal_def,rankLaw,smul_apply,Measure.restrict_apply hK,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]
  rfl

lemma rankLaw_ac (ν : Measure ℝ) (I : Set ℝ) : rankLaw ν I ≪ ν := by
  intro K hK
  rw [rankLaw,smul_apply,(Measure.restrict_le_self.absolutelyContinuous hK),smul_zero]

variable {P : Measure Pt} {x z y : ℝ} {I : Set ℝ}
  {A : ℕ → Finset Pt} {l : CutFamily} {ε : ℕ → ℝ}

lemma diagonal_diffuse [NullSingletonClass (rho P)] (x z y : ℝ) :
    NullSingletonClass (diagonalLaw P x z y) := by
  constructor
  intro r
  exact diagonal_dom _ _ _ _ (measure_singleton r)

lemma inner_interval (hc : ColumnRanks P x z y) (hne : diagonalLaw P x z y ≠ 0) :
    ∃ a b, x < a ∧ b < y ∧ 0 < diagonalLaw P x z y (Icc a b) := by
  have hf := hc.finite_diagonal
  have ha : ∀ᵐ r ∂diagonalLaw P x z y, r ∈ Ioo x y :=
    (diagonal_dom _ _ _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  have hp : 0 < diagonalLaw P x z y (Ioo x y) := by
    rw [← Measure.restrict_apply_univ,Measure.restrict_eq_self_of_ae_mem ha]
    exact lt_of_le_of_ne bot_le (Measure.measure_univ_ne_zero.mpr hne).symm
  obtain ⟨K,hK,hc',hpos⟩ := measurableSet_Ioo.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hp
  have hne' := nonempty_of_measure_ne_zero hpos.ne'
  obtain ⟨a,ha,hl⟩ := hc'.exists_isLeast hne'
  obtain ⟨b,hb,hu⟩ := hc'.exists_isGreatest hne'
  exact ⟨a,b,(hK ha).1,(hK hb).2,hpos.trans_le (measure_mono fun _ h => ⟨hl h,hu h⟩)⟩

lemma interval_boundary {ν : Measure ℝ} [NullSingletonClass ν] {a b : ℝ} :
    ν (interior (Icc a b)) = ν (Icc a b) := by
  rw [interior_Icc]
  exact measure_congr Ioo_ae_eq_Icc

variable [NullSingletonClass (rho P)] {a b : ℝ}

theorem retain_size (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hc : ColumnRanks P x z y) (hr : Respects A l P x z y) (ht : CutLimits A l ε P x z y)
    (hs : Tendsto (fun j => (A j).card * ε j) atTop atTop) (hi : Icc a b ⊆ Ioo x y)
    (hpos : 0 < diagonalLaw P x z y (Icc a b)) :
    Tendsto (fun n => ((retain (A n) (l n) (Icc a b)).card:ℝ) / ((A n).card * ε n)) atTop
        (𝓝 ((diagonalLaw P x z y).real (Icc a b))) ∧
      Tendsto (fun n => (retain (A n) (l n) (Icc a b)).card) atTop atTop := by
  have hf := hc.finite_diagonal
  have hd := diagonal_diffuse (P := P) x z y
  have hlim := band_limit hn hc hr ht hs (zero_lt_one : (0:ℚ) < 1)
    isCompact_Icc hi interval_boundary
  simp only [Rat.cast_one,Rat.cast_zero,sub_zero,one_mul] at hlim
  refine ⟨hlim,(tendsto_natCast_atTop_iff (R := ℝ)).mp ?_⟩
  have hreal := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  apply (hlim.pos_mul_atTop hreal hs).congr'
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hp
  exact div_mul_cancel₀ _ hp.ne'

theorem relative_count (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hc : ColumnRanks P x z y) (hr : Respects A l P x z y) (ht : CutLimits A l ε P x z y)
    (hs : Tendsto (fun j => (A j).card * ε j) atTop atTop) (hi : Icc a b ⊆ Ioo x y)
    (hpos : 0 < diagonalLaw P x z y (Icc a b)) (r : ℝ) {u v : ℚ} (huv : u < v) :
    Tendsto (fun n => ((band (A n) (l n) (Icc a (min r b)) u v).card:ℝ) /
        (retain (A n) (l n) (Icc a b)).card) atTop
      (𝓝 (((v:ℝ)-u) * (rankLaw (diagonalLaw P x z y) (Icc a b)).real (Iic r))) := by
  have hf := hc.finite_diagonal
  have hd := diagonal_diffuse (P := P) x z y
  have hK : Icc a (min r b) ⊆ Ioo x y :=
    (Icc_subset_Icc le_rfl (min_le_right _ _)).trans hi
  have hnum := band_limit hn hc hr ht hs huv isCompact_Icc hK interval_boundary
  have hden := (retain_size hn hc hr ht hs hi hpos).1
  have hreal := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hset : Iic r ∩ Icc a b = Icc a (min r b) := by ext; simp [and_left_comm]
  rw [rankLaw_real measurableSet_Iic,hset,← mul_div_assoc]
  refine (hnum.div hden hreal.ne').congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hp
  exact div_div_div_cancel_right₀ hp.ne' _ _

end
end BLBC.Sweep
