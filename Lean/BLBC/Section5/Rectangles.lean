import BLBC.Section5.Signed

/-!
# From countably many tests to all Borel rectangles

For a fixed second argument both sides are signed measures in the first
argument. Rational closed half-lines determine them. Antisymmetry lets
us repeat this argument in the second argument.
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology
noncomputable section

def Rectangles (κ : Measure Pt) : Prop :=
  ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
    κ.real (A ×ˢ B) - κ.real (B ×ˢ A) = det2 (onSet κ A) (onSet κ B)

variable {κ : Measure Pt} [IsFiniteMeasure κ] {g : ℝ → ℝ}

lemma extend_first (hg : UnitTest g) (hu : moment κ (fun _ => 1) = (1,0))
    (hr : ∀ a n, bracket κ (ramp a n) g = det2 (moment κ (ramp a n)) (moment κ g))
    {A : Set ℝ} (hA : MeasurableSet A) :
    bracket κ (ind A) g = det2 (moment κ (ind A)) (moment κ g) := by
  let v := moment κ g
  let D := derivative κ
  let ν : SignedMeasure ℝ := v.2 • D.1 - v.1 • D.2
  have he (S : Set ℝ) (hs : MeasurableSet S) : ν S = det2 (moment κ (ind S)) v := by
    rw [← onSet_eq hs]
    simp only [ν,D,sub_apply,smul_apply,smul_eq_mul,det2,onSet]
    ring
  have h : signed κ g = ν := by
    refine VectorMeasure.ext_of_generateFrom _ ?_ Real.borel_eq_generateFrom_Iic_rat
      Real.isPiSystem_Iic_rat ?_
    · intro S hS
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hS
      obtain rfl : S = Set.Iic (a:ℝ) := ha
      rw [signed_apply hg measurableSet_Iic,he _ measurableSet_Iic]
      have hc : Continuous (fun u => det2 u v) := by unfold det2; fun_prop
      exact tendsto_nhds_unique_of_eventuallyEq (bracket_ramp_limit κ a hg)
        (hc.continuousAt.tendsto.comp (moment_ramp_limit κ a)) (Eventually.of_forall (hr a))
    · rw [signed_apply hg MeasurableSet.univ,he _ MeasurableSet.univ,
        show ind Set.univ = (fun _ => 1) by simp [ind],hu]
      simp [v,det2,moment]
  rw [← signed_apply hg hA,h,he A hA]

theorem rectangles_of_ramps (hu : moment κ (fun _ => 1) = (1,0))
    (hr : ∀ a n b m, bracket κ (ramp a n) (ramp b m) =
      det2 (moment κ (ramp a n)) (moment κ (ramp b m))) : Rectangles κ := by
  intro A B hA hB
  rw [← bracket_ind hA hB,onSet_eq hA,onSet_eq hB]
  apply extend_first (ind_test hB) hu _ hA
  intro a n
  rw [bracket_flip κ (ind B) (ramp a n),
    extend_first (ramp_test a n) hu (fun b m => hr b m a n) hB]
  unfold det2
  ring

end
end BLBC.Sweep
