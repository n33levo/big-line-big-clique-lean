import Manuscript.Flux
/-! Discrete boundary formula for the integrated weak gradients. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

open Spatial
variable {ω : Process} {i : Test} {b : Bool} {g : Grid} {a r : ℕ}

def along (b : Bool) (a r : ℕ) := if b then a else r
def across (b : Bool) (a r : ℕ) := if b then r else a

lemma rect_flux (i : Test) (b : Bool) (g : Grid) (a r : ℕ) (ω : Process) :
    Spatial.rect shift (along b a r) (across b a r) g (flux i b) ω =
      (a:ℝ)⁻¹ * ((r:ℝ)⁻¹ * ∑ j ∈ Finset.range r,
        (face i b (g + a • axisDir b + j • axisDir (!b)) ω -
         face i b (g + j • axisDir (!b)) ω)) := by
  have h (j : ℕ) : (∑ k ∈ Finset.range a, flux i b
      (shift (g + k • axisDir b + j • axisDir (!b)) ω)) =
      face i b (g + a • axisDir b + j • axisDir (!b)) ω -
        face i b (g + j • axisDir (!b)) ω := by
    let F := fun k : ℕ => face i b (g + k • axisDir b + j • axisDir (!b)) ω
    calc
      _ = ∑ k ∈ Finset.range a, (F (k+1) - F k) := by
        refine sum_congr rfl fun k _ => ?_
        rw [flux_shift]
        simp only [F,succ_nsmul]
        rw [show g + k • axisDir b + j • axisDir (!b) + axisDir b =
          g + (k • axisDir b + axisDir b) + j • axisDir (!b) by abel]
      _ = _ := by rw [sum_range_sub]; simp [F]
  simp_rw [← h]
  cases b
  · simp only [Spatial.rect,along,across,axisDir,Bool.not_false,Bool.false_eq_true,↓reduceIte]
    rw [mul_left_comm]
    simp [east,north,add_assoc,Prod.mk_add_mk]
  · simp only [Spatial.rect,along,across,axisDir,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    rw [sum_comm]
    simp [east,north,add_assoc,Prod.mk_add_mk]

lemma close_face (i : Test) (b : Bool) (g : Grid) (ω : Process) {j r : ℕ} (hj : j < r) :
    |face i b (g + j • axisDir (!b)) ω - U i ω (vector g)| ≤ (bound i:ℝ) * r := by
  let h := g + j • axisDir (!b)
  have h₀ := (U_lip i ω).norm_sub_le (vector h) (vector g)
  have hv : ‖vector h - vector g‖ = j := by
    unfold h
    rw [vector_add,add_sub_cancel_left,vector_nsmul,norm_smul,
      Real.norm_natCast,axis_norm,mul_one]
  rw [hv,Real.norm_eq_abs] at h₀
  refine (abs_sub_le _ (U i ω (vector h)) _).trans ((add_le_add (face_err _ _ _ _) h₀).trans ?_)
  have hj' : (1:ℝ)+j ≤ r := by exact_mod_cast (show 1+j ≤ r by omega)
  linarith [mul_le_mul_of_nonneg_left hj' (bound i).coe_nonneg]

def secant (i : Test) (b : Bool) (g : Grid) (a : ℕ) (ω : Process) :=
  (a:ℝ)⁻¹ * (U i ω (vector (g + a • axisDir b)) - U i ω (vector g))

theorem rect_error (i : Test) (b : Bool) (g : Grid) (a : ℕ) (hr : 0 < r) (ω : Process) :
    dist (Spatial.rect shift (along b a r) (across b a r) g (flux i b) ω)
      (secant i b g a ω) ≤ 2 * (bound i:ℝ) * ((r:ℝ) / a) := by
  let F := fun j : ℕ => face i b (g + a • axisDir b + j • axisDir (!b)) ω -
    face i b (g + j • axisDir (!b)) ω
  let c := U i ω (vector (g + a • axisDir b)) - U i ω (vector g)
  have h (j) (hj : j ∈ Finset.range r) : |F j - c| ≤ 2 * (bound i:ℝ) * r := by
    have h₁ := close_face i b (g + a • axisDir b) ω (mem_range.mp hj)
    have h₂ := close_face i b g ω (mem_range.mp hj)
    unfold F c
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  have ht := (abs_sum_le_sum_abs _ (Finset.range r)).trans (sum_le_sum h)
  rw [sum_const,card_range,nsmul_eq_mul] at ht
  have e : (r:ℝ)⁻¹ * ∑ _j ∈ Finset.range r, c = c := by
    rw [sum_const,card_range,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity : (r:ℝ) ≠ 0)]
  rw [rect_flux,Real.dist_eq]
  change |(a:ℝ)⁻¹ * ((r:ℝ)⁻¹ * ∑ j ∈ Finset.range r, F j) - (a:ℝ)⁻¹ * c| ≤ _
  conv_lhs => arg 1; rhs; rhs; rw [← e]
  rw [← mul_sub,← mul_sub,← sum_sub_distrib,abs_mul,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ (a:ℝ)⁻¹),abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)).trans ?_
  rw [inv_mul_cancel_left₀ (by positivity : (r:ℝ) ≠ 0)]
  exact le_of_eq (by ring)

end
end BLBC.Sweep.Local.Manuscript
