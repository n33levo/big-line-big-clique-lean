import Manuscript.Flux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! The face formula is the actual integral of the corresponding
directional derivative. Each parallel slice is absolutely continuous. -/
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

def cellDerivative (i : Test) (b : Bool) (ω : Process) :=
  ∫ t in Set.Icc (0:ℝ) 1, ∫ s in (0:ℝ)..1, deriv (fun x : ℝ =>
    U i ω (t • vector (axisDir (!b)) + x • vector (axisDir b))) s

lemma cellDerivative_eq (i : Test) (b : Bool) : cellDerivative i b = flux i b := by
  funext ω
  rw [flux,face,face,← integral_sub (face_int i b _ ω) (face_int i b _ ω)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  let f := fun x : ℝ => U i ω (t • vector (axisDir (!b)) + x • vector (axisDir b))
  have hf : LipschitzWith (bound i) f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ((U_lip i ω).dist_le_mul _ _).trans ?_
    rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,axis_norm,mul_one,dist_eq_norm]
  have ha : AbsolutelyContinuousOnInterval f 0 1 :=
    hf.lipschitzOnWith.absolutelyContinuousOnInterval
  simpa only [f,one_smul,zero_smul,vector_zero] using ha.integral_deriv_eq_sub

end
end BLBC.Sweep.Local.Manuscript
