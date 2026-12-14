import BLBC.Section8.Growth

/-!
# Factorial scales and their rational subgrids

For every fixed denominator d+1 the averaging squares eventually
contain an integer number of cells along each side.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Spatial

def denom (d : ℕ) := d+1
def width (d n : ℕ) := n.factorial / denom d
def node (d : ℕ) (g : Grid) := (denom d:ℝ)⁻¹ • vector g

lemma denom_pos (d : ℕ) : 0 < denom d := Nat.succ_pos _

lemma width_limit (d : ℕ) : Tendsto (width d) atTop atTop :=
  (Nat.tendsto_div_const_atTop (denom_pos d).ne').comp factorial_tendsto_atTop

lemma width_mul {n d : ℕ} (h : denom d ≤ n) : denom d * width d n = n.factorial :=
  Nat.mul_div_cancel' (Nat.dvd_factorial (denom_pos d) h)

lemma blow_node (i : Test) (ω : Process) (g : Grid) {n d : ℕ} (h : denom d ≤ n) :
    blow i ω n.factorial (node d g) =
      (denom d:ℝ)⁻¹ * blow i ω (width d n) (vector g) := by
  have hd : (denom d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (denom_pos d).ne'
  rw [blow,blow,node,← width_mul h,Nat.cast_mul,mul_inv,mul_comm (denom d:ℝ),
    mul_smul,smul_inv_smul₀ hd,mul_assoc]

lemma blow_lip (i : Test) (ω : Process) (n : ℕ) : LipschitzWith (bound i) (blow i ω n) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist ((n:ℝ)⁻¹ • U i ω ((n:ℝ) • x)) ((n:ℝ)⁻¹ • U i ω ((n:ℝ) • y)) ≤ _
  rw [dist_smul₀,norm_inv,Real.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((U_lip i ω).dist_le_mul _ _) (by positivity)).trans ?_
  rw [dist_smul₀,Real.norm_natCast]
  by_cases hn : n = 0
  · simp [hn,mul_nonneg (NNReal.coe_nonneg _) dist_nonneg]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  exact le_of_eq (by field_simp)

lemma near_node (d : ℕ) (x : Pt) :
    dist x (node d (grid ((denom d:ℝ) • x))) ≤ (denom d:ℝ)⁻¹ := by
  have hd : (denom d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (denom_pos d).ne'
  have h : (denom d:ℝ) • x - vector (grid ((denom d:ℝ) • x)) ∈ unitCell := in_window _
  rw [dist_eq_norm,node,← inv_smul_smul₀ hd x] -- restore the scale only in the first term
  simp only [smul_inv_smul₀ hd]
  rw [← smul_sub,norm_smul,norm_inv,Real.norm_natCast]
  exact mul_le_of_le_one_right (by positivity) (unit_norm h)

variable {π : ProbabilityMeasure Process} {φ : ℕ → ℕ}

theorem nodes_converge (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process)) :
    ∃ (G : Test → Process → Pt) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ i, Measurable (G i)) ∧
      ∀ᵐ ω ∂(π : Measure Process), ∀ i d g,
        Tendsto (fun k => blow i ω (φ k).factorial (node d g)) atTop
          (𝓝 (evalGrad (G i ω) (node d g))) := by
  choose G hG h using drift_limit ht
  have ha (p : Test × ℕ × Grid) :=
    (h p.1 p.2.2).comp (width_limit p.2.1)
  obtain ⟨φ,hφ,hω⟩ := diagonal ha
  refine ⟨G,φ,hφ,hG,?_⟩
  filter_upwards [hω] with ω hw i d g
  have he : evalGrad (G i ω) (node d g) = (denom d:ℝ)⁻¹ * evalGrad (G i ω) (vector g) := by
    rw [node,map_smul,smul_eq_mul]
  rw [he]
  refine ((hw (i,d,g)).const_mul (denom d:ℝ)⁻¹).congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (denom d))] with k hk
  exact (blow_node i ω g hk).symm

end
end BLBC.Sweep.Local

