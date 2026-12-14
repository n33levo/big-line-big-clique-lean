import BLBC.Section10.Closure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Strong local L² convergence for bounded approximations. -/
namespace BLBC.Sweep.Fields.Manuscript
open Classical MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000
open Layers Second ProbabilityTheory

variable {ξ : Measure ℝ} {f w : Pt → Pt} {x y u v a b c d r M : ℝ}

variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

theorem bounded_L2 (μ : Measure Pt) [IsFiniteMeasure μ] (a : ℕ → Pt → E) (b : Pt → E)
    (ha : ∀ n, Measurable (a n)) (hb : Measurable b) (C : ℝ)
    (hua : ∀ n, ∀ᵐ z ∂μ, ‖a n z‖ ≤ C) (hub : ∀ᵐ z ∂μ, ‖b z‖ ≤ C)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun n => a n z - b z) atTop (𝓝 0)) :
    Tendsto (fun n => (MemLp.of_bound (p := 2)
      (ha n).aestronglyMeasurable C (hua n)).toLp (a n)) atTop
      (𝓝 ((MemLp.of_bound (p := 2) hb.aestronglyMeasurable C hub).toLp b)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr
  let F (n : ℕ) (z : Pt) := ‖a n z - b z‖ₑ ^ (2:ℝ)
  have h₁ (n) : Measurable (F n) := by unfold F; fun_prop
  have h₂ (n) : F n ≤ᵐ[μ] (fun _ => ‖(C+C:ℝ)‖ₑ ^ (2:ℝ)) := by
    filter_upwards [hua n,hub] with z hu hv
    apply ENNReal.rpow_le_rpow _ (by positivity)
    exact eNorm_le_iff_norm_le.mpr ((norm_sub_le _ _).trans
      ((add_le_add hu hv).trans (le_trans (le_abs_self _) (Real.norm_eq_abs _).ge)))
  have h₃ : (∫⁻ _ : Pt, ‖(C+C:ℝ)‖ₑ ^ (2:ℝ) ∂μ) ≠ ∞ := by
    rw [lintegral_const]
    finiteness
  have h₄ : ∀ᵐ z ∂μ, Tendsto (fun n => F n z) atTop (𝓝 (0:ℝ≥0∞)) := by
    filter_upwards [ht] with z hz
    simpa [F] using hz.eNorm.ennrpow_const 2
  have h := (tendsto_lintegral_of_dominated_convergence (f := fun _ => 0)
    _ h₁ h₂ h₃ h₄).ennrpow_const (1/2)
  simp only [lintegral_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (μ := μ) (by norm_num) (by norm_num)
    ((ha n).sub hb).aestronglyMeasurable]
  simp [F]

variable (μ : Measure Pt) [IsFiniteMeasure μ]

lemma field_mem (h : ∀ᵐ z ∂μ, z ∈ square) (A : Mat) : MemLp (asField A) 2 μ := by
  obtain ⟨C,hC⟩ := square_compact.exists_bound_of_continuousOn (field_cont A).continuousOn
  exact MemLp.of_bound (field_cont A).aestronglyMeasurable C (h.mono fun _ hz => hC _ hz)

def fields (h : ∀ᵐ z ∂μ, z ∈ square) : Mat →ₗ[ℝ] Lp Pt 2 μ where
  toFun A := (field_mem μ h A).toLp _
  map_add' A B := by
    rw [← MemLp.toLp_add]
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr (Eventually.of_forall (congrFun (map_add asField A B)))
  map_smul' c A := by
    change _ = c • _
    rw [← MemLp.toLp_const_smul]
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr (Eventually.of_forall (congrFun (map_smul asField c A)))

lemma closed_L2 (hs : ∀ᵐ z ∂μ, z ∈ square) (hw : Measurable w)
    (A : ℕ → Mat) (C : ℝ) (hA : ∀ n, ∀ᵐ z ∂μ, ‖asField (A n) z‖ ≤ C)
    (hb : ∀ᵐ z ∂μ, ‖w z‖ ≤ C)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun n => asField (A n) z - w z) atTop (𝓝 0)) :
    ∃ M, ∀ᵐ z ∂μ, w z = asField M z := by
  let W := LinearMap.range (fields μ hs)
  have h := bounded_L2 μ _ _ (fun n => (field_cont (A n)).measurable) hw C hA hb ht
  have hh := W.isClosed_of_finiteDimensional.mem_of_tendsto h
    (Eventually.of_forall fun n => ⟨A n,rfl⟩)
  obtain ⟨M,he⟩ := hh
  exact ⟨M,((MemLp.toLp_eq_toLp_iff (field_mem μ hs M)
    (MemLp.of_bound hw.aestronglyMeasurable C hb)).mp he).symm⟩

end
end BLBC.Sweep.Fields.Manuscript
