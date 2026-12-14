import BLBC.Section8.Lemma81
import BLBC.Section8.Expectation
import BLBC.Section8.Rectangular

/-!
# Directional growth of the pointed prefixes
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Spatial

def U (i : Test) (ω : Process) : C(Pt,ℝ) := (ω.2.2 i).val

lemma U_zero (i : Test) (ω : Process) : U i ω 0 = 0 := (ω.2.2 i).property.2

lemma U_lip (i : Test) (ω : Process) : LipschitzWith (bound i) (U i ω) := (ω.2.2 i).property.1


lemma U_cont (i : Test) (x : Pt) : Continuous (fun ω => U i ω x) :=
  (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd.snd)).eval continuous_const

variable {π : ProbabilityMeasure Process}

lemma U_int (π : ProbabilityMeasure Process) (i : Test) (x : Pt) :
    Integrable (fun ω => U i ω x) (π : Measure Process) := by
  refine Integrable.of_bound (U_cont i x).aestronglyMeasurable (bound i * ‖x‖)
    (ae_of_all _ fun ω => ?_)
  simpa only [U_zero,sub_zero] using (U_lip i ω).norm_sub_le x 0

def steps (π : ProbabilityMeasure Process) (i : Test) (g : Grid) :
    Lp ℝ 1 (π : Measure Process) :=
  (U_int π i (vector g)).toL1 _


def blow (i : Test) (ω : Process) (R : ℕ) (x : Pt) : ℝ :=
  (R:ℝ)⁻¹ * U i ω ((R:ℝ) • x)

def drift (G : Grid →+ Lp ℝ 1 (π : Measure Process)) (ω : Process) : Pt :=
  (G east ω,G north ω)


end
end BLBC.Sweep.Local
