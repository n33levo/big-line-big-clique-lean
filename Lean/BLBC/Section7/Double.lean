import BLBC.Section7.Vertices
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Independent sampling from a disintegrated measure

Rearrange the two base variables ahead of the two conditional
variables. Applied first to velocities, then to heights, this
reduces the change of variables to a two-dimensional one.
-/
namespace BLBC.Sweep.Second
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

variable {E F : Type} [MeasurableSpace E] [MeasurableSpace F]

def weave (x : E × E) (v : F × F) := ((x.1,v.1),(x.2,v.2))

lemma weave_meas : Measurable (Function.uncurry (weave (E := E) (F := F))) := by
  unfold Function.uncurry weave
  fun_prop

lemma double_sample (ρ : Measure E) [SFinite ρ] (κ : Kernel E F) [IsSFiniteKernel κ]
    {G : (E × F) × (E × F) → ℝ≥0∞} (hg : Measurable G) :
    (∫⁻ z, G z ∂(ρ ⊗ₘ κ).prod (ρ ⊗ₘ κ)) =
      ∫⁻ x, ∫⁻ v, G (weave x v) ∂(κ x.1).prod (κ x.2) ∂ρ.prod ρ := by
  have hm : Measurable (fun x : E × E => ∫⁻ v, G (weave x v) ∂(κ x.1).prod (κ x.2)) := by
    have h := Measurable.lintegral_kernel_prod_right (κ := κ ∥ₖ κ)
      (f := fun x v => G (weave x v)) (hg.comp weave_meas)
    simpa only [Kernel.parallelComp_apply] using h
  rw [lintegral_prod _ hg.aemeasurable, Measure.lintegral_compProd hg.lintegral_prod_right',
    lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro x
  let H := fun (u : F × E) (w : F) => G ((x,u.1),(u.2,w))
  have hh : Measurable (Function.uncurry H) := by unfold H Function.uncurry; fun_prop
  have hi : Measurable (fun u : F × E => ∫⁻ w, H u w ∂κ u.2) := by
    have h := Measurable.lintegral_kernel_prod_right
      (κ := κ.comap Prod.snd measurable_snd) hh
    simpa only [Kernel.comap_apply] using h
  calc
    _ = ∫⁻ v, ∫⁻ y, ∫⁻ w, H (v,y) w ∂κ y ∂ρ ∂κ x := by
      apply lintegral_congr
      intro v
      exact Measure.lintegral_compProd (hg.comp measurable_prodMk_left)
    _ = ∫⁻ y, ∫⁻ v, ∫⁻ w, H (v,y) w ∂κ y ∂κ x ∂ρ :=
      lintegral_lintegral_swap (f := fun v y => ∫⁻ w, H (v,y) w ∂κ y) hi.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      exact (lintegral_prod (fun vw => G (weave (x,y) vw))
        (hg.comp (by unfold weave; fun_prop)).aemeasurable).symm

lemma double_prod (ρ : Measure E) [SFinite ρ] (η : Measure F) [SFinite η]
    {G : (E × F) × (E × F) → ℝ≥0∞} (hg : Measurable G) :
    (∫⁻ z, G z ∂(ρ.prod η).prod (ρ.prod η)) =
      ∫⁻ x, ∫⁻ v, G (weave x v) ∂η.prod η ∂ρ.prod ρ := by
  simpa only [Measure.compProd_const,Kernel.const_apply] using double_sample ρ (Kernel.const E η) hg

end
end BLBC.Sweep.Second
