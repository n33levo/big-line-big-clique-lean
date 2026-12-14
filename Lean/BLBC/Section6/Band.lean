import BLBC.Section6.Nested
import BLBC.Section6.ProbeLimit

/-!
# Count limits between two diagonal cuts
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset Set Classical BoundedContinuousFunction
open scoped ENNReal
noncomputable section

def bandSum (A : Finset Pt) (l : Param → Pt) (ε : ℝ) (U : Set ℝ) (a b : ℚ) (g : ℝ → ℝ) :=
  (∑ p ∈ band A l U a b, g (R A p)) / (A.card * ε)

lemma bandSum_eq {A : Finset Pt} {l : Param → Pt} {ε : ℝ} {U : Set ℝ} {a b : ℚ}
    (h : ∀ p ∈ A, R A p ∈ U →
      lineHeight (l (level a)) (X A p) < lineHeight (l (level b)) (X A p))
    {g : ℝ → ℝ} (hg : Function.support g ⊆ U) :
    bandSum A l ε U a b g = changeCount A (l (level a)) (l (level b)) g ε := by
  unfold bandSum changeCount cutSum band belowCut
  rw [sum_filter,sum_filter,sum_filter,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro p hp
  by_cases hu : R A p ∈ U
  · have hh := h p hp hu
    by_cases ha : p.2 < lineHeight (l (level a)) (X A p)
    · simp [ha,ha.trans hh,ha.not_ge]
    · simp [hu,ha,le_of_not_gt ha]
  · simp [Function.notMem_support.mp (mt (@hg _) hu)]

lemma bandSum_ind {A : Finset Pt} {l : Param → Pt} {ε : ℝ} {U K : Set ℝ} {a b : ℚ}
    (hk : K ⊆ U) :
    bandSum A l ε U a b (ind K) = (band A l K a b).card / (A.card * ε) := by
  have he : (band A l U a b).filter (fun p => R A p ∈ K) = band A l K a b := by
    ext p
    simp only [mem_filter,mem_band]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun h => ⟨⟨h.1,hk h.2.1,h.2.2⟩,h.2.1⟩⟩
  unfold bandSum ind
  simp only [Set.indicator,← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]

variable {P : Measure Pt} {x z y : ℝ} {a b : ℚ}

lemma dot_level (P : Measure Pt) (x z y r : ℝ) (a b : ℚ) :
    dot (direction P r) (move P x z y (level b) - move P x z y (level a)) =
      ((b:ℝ)-a) * gain P x z y r := by
  have he (v w d : Pt) : dot d (v-w) = dot d v - dot d w := by
    simp [dot]
    ring
  rw [he,move,move,dot_cut,dot_cut,gain,weight]
  simp only [level]
  ring

lemma level_integral (hc : ColumnRanks P x z y) {g : ℝ →ᵇ ℝ}
    (hg : Function.support (⇑g) ⊆ Ioo x y) (a b : ℚ) :
    dot (vectorIntegral (derivative P) g) (move P x z y (level b) - move P x z y (level a)) =
      ((b:ℝ)-a) * ∫ r, g r ∂diagonalLaw P x z y := by
  rw [dot_integral,diagonalLaw,integral_withDensity_eq_integral_toReal_smul
    (gain_meas _ _ _ _).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  symm
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioo x y) (fun r hr => by rw [Function.notMem_support.mp (mt (@hg r) hr),zero_mul]))
  apply integral_congr_ae
  filter_upwards [hc.gain_pos] with r hr
  rw [dot_level,ENNReal.toReal_ofReal hr.le,smul_eq_mul]
  ring

variable {A : ℕ → Finset Pt} {l : CutFamily} {ε : ℕ → ℝ}

theorem band_limit (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hc : ColumnRanks P x z y) (hr : Respects A l P x z y) (ht : CutLimits A l ε P x z y)
    (hs : Tendsto (fun j => (A j).card * ε j) atTop atTop) (hab : a < b)
    {K : Set ℝ} (hk : IsCompact K) (hK : K ⊆ Ioo x y)
    (he : diagonalLaw P x z y (interior K) = diagonalLaw P x z y K) :
    Tendsto (fun n => ((band (A n) (l n) K a b).card:ℝ) / ((A n).card * ε n)) atTop
      (𝓝 (((b:ℝ)-a) * (diagonalLaw P x z y).real K)) := by
  have hf := hc.finite_diagonal
  let M := fun n => bandSum (A n) (l n) (ε n) (Ioo x y) a b
  have hm : ∀ᶠ n in atTop, Monotone (M n) ∧ M n 0 = 0 := by
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hp
    refine ⟨fun _ _ h => div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) hp.le,?_⟩
    simp [M,bandSum]
  have hv : 0 < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast hab)
  refine (probe_mass_limit isOpen_Ioo hk hK he hv hm ?_).congr'
    (Eventually.of_forall (fun _ => bandSum_ind hK))
  intro i hi
  rw [← level_integral hc hi]
  refine (ht i (level a) (level b)).congr' ?_
  filter_upwards [nested hn hc hr hab] with n h
  exact (bandSum_eq (fun p hp hu => h p hp (Ioo_subset_Icc_self hu)) hi).symm

end
end BLBC.Sweep
