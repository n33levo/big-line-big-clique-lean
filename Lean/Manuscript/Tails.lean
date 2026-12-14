import BLBC.Section8.NoLoss
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! The short-pair estimate in §10.2. Use a continuous tent majorized by
the short-pair indicator, so the finite first moments are available. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

open BoundedContinuousFunction
variable {τ : Measure View} [IsFiniteMeasure τ]
  {ρ : ℕ → ProbabilityMeasure Process} {L : ℕ}

def short (k : ℕ) : View →ᵇ ℝ :=
  ofNormedAddCommGroup (fun z => max (1-k*gap z) 0)
    ((continuous_const.sub (continuous_const.mul gap_cont)).max continuous_const) 1 fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ (mul_nonneg (by positivity) (gap_nonneg _))) zero_le_one


def X := observe (1 : View →ᵇ ℝ)
def Y (k : ℕ) := observe (short k)

lemma X_meas : Measurable X := observe_meas (1 : View →ᵇ ℝ).continuous.measurable
lemma X_pos (ω) : 0 ≤ X ω := by unfold X observe; exact sum_nonneg fun _ _ => zero_le_one


def tail (K : ℝ) (ω : Process) := if K < X ω then X ω else 0


lemma truncate_bound (K : ℝ) (ν : Measure Process) :
    value ν X ≤ value ν (fun ω => min (X ω) K) + value ν (tail K) := by
  unfold value
  rw [← lintegral_add_left (X_meas.min measurable_const).ennreal_ofReal]
  refine lintegral_mono fun ω => ?_
  unfold tail
  split
  · exact le_add_self
  · rw [min_eq_left (by order)]
    exact le_self_add

end
end BLBC.Sweep.Local.Manuscript
