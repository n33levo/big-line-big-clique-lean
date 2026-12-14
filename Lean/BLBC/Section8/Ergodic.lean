import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# The mean ergodic theorem in L¹ for a probability preserving map

Start with the Hilbert space theorem in L². The averages are
nonexpansive on L¹, so their Cauchy property extends from simple
functions to every integrable function.
-/
namespace BLBC.Sweep.Spatial
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 550000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def avg (T : E →ₗᵢ[ℝ] E) (n : ℕ) (x : E) := birkhoffAverage ℝ T id n x

lemma iter_norm (T : E →ₗᵢ[ℝ] E) (n : ℕ) (x : E) : ‖T^[n] x‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',T.norm_map,ih]

lemma iter_add (T : E →ₗᵢ[ℝ] E) (n : ℕ) (x y : E) :
    T^[n] (x+y) = T^[n] x + T^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]

lemma avg_add (T : E →ₗᵢ[ℝ] E) (n : ℕ) (x y : E) :
    avg T n (x+y) = avg T n x + avg T n y := by
  simp only [avg,birkhoffAverage,birkhoffSum,id_eq,iter_add,sum_add_distrib,smul_add]

lemma avg_lip (T : E →ₗᵢ[ℝ] E) (n : ℕ) : LipschitzWith 1 (avg T n) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  apply (dist_birkhoffAverage_birkhoffAverage_le ℝ T id n x y).trans
  have h (i : ℕ) : dist (T^[i] x) (T^[i] y) ≤ dist x y :=
    (T.isometry.lipschitzWith.iterate i).dist_le_mul x y |>.trans (by simp)
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg n)).trans ?_
  rcases eq_or_ne n 0 with hn|hn
  · simp [hn]
  simp [mul_div_cancel_left₀,hn]

lemma avg_closed (T : E →ₗᵢ[ℝ] E) :
    IsClosed {x | CauchySeq (fun n => avg T n x)} := by
  let F := fun i : ℕ × ℕ => fun x => dist (avg T i.1 x) (avg T i.2 x)
  have h : UniformEquicontinuous F := by
    refine LipschitzWith.uniformEquicontinuous F 2 fun i => ?_
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_dist_dist_le (avg T i.1 x) (avg T i.2 x) (avg T i.1 y) (avg T i.2 y)).trans
    simpa only [NNReal.coe_one,one_mul,NNReal.coe_ofNat,two_mul] using
      add_le_add ((avg_lip T i.1).dist_le_mul x y) ((avg_lip T i.2).dist_le_mul x y)
  simp only [cauchySeq_iff_tendsto_dist_atTop_0]
  exact h.equicontinuous.isClosed_setOfPred_tendsto continuous_const

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {t : Ω → Ω}

def pull (p : ℝ≥0∞) [Fact (1 ≤ p)] (ht : MeasurePreserving t μ μ) :
    Lp ℝ p μ →ₗᵢ[ℝ] Lp ℝ p μ := Lp.compMeasurePreservingₗᵢ ℝ t ht

def toOne : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ where
  toFun x := ⟨x.1,Lp.antitone (by norm_num : (1:ℝ≥0∞) ≤ 2) x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toOne_lip : LipschitzWith 1 (toOne (μ := μ)) := by
  intro x y
  rw [ENNReal.coe_one,one_mul,Lp.edist_def,Lp.edist_def]
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)

lemma toOne_avg (ht : MeasurePreserving t μ μ) (n : ℕ) (x : Lp ℝ 2 μ) :
    toOne (avg (pull 2 ht) n x) = avg (pull 1 ht) n (toOne x) := by
  have h : Function.Semiconj toOne (pull 2 ht) (pull 1 ht) := fun _ => rfl
  simp only [avg,birkhoffAverage,birkhoffSum,id_eq,map_smul,map_sum,
    show ∀ i, toOne ((pull 2 ht)^[i] x) = (pull 1 ht)^[i] (toOne x) from
      fun i => h.iterate_right i x]

theorem avg_converges (ht : MeasurePreserving t μ μ) (x : Lp ℝ 1 μ) :
    ∃ y, Tendsto (fun n => avg (pull 1 ht) n x) atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  refine Lp.induction ENNReal.one_ne_top
    (fun x : Lp ℝ 1 μ => CauchySeq (fun n => avg (pull 1 ht) n x)) ?_ ?_
    (avg_closed _) x
  · intro c S hs hS
    let y := indicatorConstLp 2 hs hS.ne c
    have h := (pull 2 ht).toContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection
      (pull 2 ht).norm_toContinuousLinearMap_le y
    have he := (toOne_lip.continuous.continuousAt.tendsto.comp h).cauchySeq
    change CauchySeq (fun n => toOne (avg (pull 2 ht) n y)) at he
    simp only [toOne_avg] at he
    exact he
  · intro f g hf hg hd h₁ h₂
    simp only [avg_add]
    exact h₁.add h₂

end
end BLBC.Sweep.Spatial

