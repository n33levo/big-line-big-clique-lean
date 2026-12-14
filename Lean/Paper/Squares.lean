import Paper.Cells
import BLBC.Section8.Subgrid

/-! The fixed rational squares used for the point measures also work for
the gradients. On factorial scales every square is a union of whole cells. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset Spatial Manuscript Jacobian.Paper
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 3500
attribute [local instance] Jacobian.Manuscript.haar
variable {π : ProbabilityMeasure Process} {ω : Process} {i : Test} {b : Bool}
  {f : Pt → ℝ} {C : ℝ≥0}
open Jacobian.Paper renaming coord → gradComp


lemma square_identity (i : Test) (b : Bool) (ω : Process) (g : Grid)
    {d n : ℕ} (h : denom d ≤ n) :
    (∫ x in smallCell d g, gradComp b (blow i ω n.factorial) x) =
      volume.real (smallCell d g) * Spatial.rect shift (width d n) (width d n)
        (width d n • g) (cellDerivative i b) ω := by
  let R := n.factorial
  let W := width d n
  let S := blockSites W g
  let p := gradComp b (U i ω)
  let F := fun z => ∑ a ∈ S, (window a).indicator p z
  have hR : 0 < R := Nat.factorial_pos _
  have e (z : Pt) : (smallCell d g).indicator (fun x => p ((R:ℝ) • x)) z = F ((R:ℝ) • z) := by
    have hh : z ∈ smallCell d g ↔ grid ((R:ℝ) • z) ∈ S := by
      have hw : 0 < W := Nat.div_pos (Nat.le_trans h n.self_le_factorial) (denom_pos _)
      have hr : (R:ℝ) = (denom d:ℝ)*W := by exact_mod_cast (width_mul h).symm
      rw [smallCell_iff,cellIndex,← grid_block hw]
      rw [hr,mul_comm,mul_smul,inv_smul_smul₀ (by positivity : (W:ℝ) ≠ 0)]
    simp [F,Set.indicator,window_iff,hh,eq_comm]
  have ei : (∫ z, F z) = ∑ j ∈ Finset.range W, ∑ k ∈ Finset.range W,
      cellDerivative i b (shift (W • g + ((j:ℤ),(k:ℤ))) ω) := by
    have hi (a) : Integrable ((window a).indicator p) :=
      (coord_on (U_lip i ω) b (s := window a) (by rw [window_volume]; simp)
        ).integrable_indicator (window_meas a)
    unfold F
    rw [integral_finsetSum _ fun a _ => hi a]
    simp_rw [integral_indicator (window_meas _),show p = gradComp b (U i ω) from rfl,translated]
    rw [show S = (indices W).image (address W g) from rfl,
      Finset.sum_image (address_inj W g).injOn,indices,Finset.sum_product]
    rfl
  have hr : Module.finrank ℝ Pt = 2 := by simp [Pt,Module.finrank_prod]
  rw [integral_congr_ae (ae_restrict_of_ae (dilated i ω b hR)),
    ← integral_indicator (smallCell_meas d g)]
  change (∫ z, (smallCell d g).indicator (fun x => p ((R:ℝ) • x)) z) = _
  simp_rw [e]
  rw [Measure.integral_comp_smul_of_nonneg volume F (R:ℝ) (hR := by positivity),hr,ei,
    smul_eq_mul,Measure.real,smallCell_volume,ENNReal.toReal_inv,ENNReal.toReal_pow,
    ENNReal.toReal_natCast,Spatial.rect,show R = denom d * width d n from (width_mul h).symm,
    Nat.cast_mul]
  unfold W
  simp only [mul_inv,pow_two]
  ring

theorem squares (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂(π : Measure Process), ∀ (i : Test) d (g : Grid) b,
      Tendsto (fun k => ∫ x in smallCell d g, gradComp b (blow i ω (φ k).factorial) x)
        atTop (𝓝 (volume.real (smallCell d g) * Manuscript.gradient π i b ω)) := by
  let I := Test × ℕ × Grid × Bool
  let a := fun (p : I) n => width p.2.1 n
  have ha (p : I) : Tendsto (a p) atTop atTop := width_limit _
  have hi (p : I) : Integrable (cellDerivative p.1 p.2.2.2) (π : Measure Process) := by
    rw [cellDerivative_eq]
    exact flux_int π _ _
  obtain ⟨φ,hφ,hw⟩ := Spatial.averaging ht shift_zero shift_add
    (fun p : I => cellDerivative p.1 p.2.2.2) hi a a (fun p n => a p n • p.2.2.1) ha ha
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hw] with ω hω i d g b
  apply ((hω (i,d,g,b)).const_mul (volume.real (smallCell d g))).congr'
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (denom d))]
    with k hk using (square_identity i b ω g hk).symm

end
end BLBC.Sweep.Local.Paper
