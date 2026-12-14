import BLBC.Section9.Variance

/-!
# Measurable coefficients obtained by interpolation of iid samples
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

open ProbabilityTheory

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {Q : Set Pt} {π : ProbabilityMeasure Process}

def fit (z : Pt × Pt) := through z.1.1 z.2.1 z.1.2 z.2.2

def coefficients (ξ : Measure ℝ) (κ : VelocityKernel) (p : Pt) : Pt :=
  ∫ z, fit z ∂(original ξ κ p).prod (original ξ κ p)

def Fits (ξ : Measure ℝ) (κ : VelocityKernel) (p : Pt) :=
  ∀ᵐ z ∂original ξ κ p, z.2 = lineHeight (coefficients ξ κ p) z.1

def projKernel (ξ : Measure ℝ) [IsProbabilityMeasure ξ]
    (κ : VelocityKernel) [IsMarkovKernel κ] : VelocityKernel :=
  ⟨original ξ κ,original_meas ξ κ⟩

instance : IsMarkovKernel (projKernel ξ κ) :=
  ⟨fun p => (inferInstance : IsProbabilityMeasure (original ξ κ p))⟩


lemma measurable_kernel_ae {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {k : Kernel X Y} [IsSFiniteKernel k] {P : X → Y → Prop}
    (hp : MeasurableSet {z : X × Y | P z.1 z.2}) : MeasurableSet {x | ∀ᵐ y ∂k x, P x y} := by
  simp_rw [ae_iff]
  exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ := k) hp.compl)
    measurable_const


lemma on_model (ξ : Measure ℝ) (a : Pt) :
    ∀ᵐ z ∂model ξ a, z.2 = lineHeight a z.1 := by
  exact (ae_map_iff (graphOf_meas a).aemeasurable
    (measurableSet_eq_fun measurable_snd (by unfold lineHeight; fun_prop))).mpr
      (ae_of_all _ (fun _ => rfl))


end
end BLBC.Sweep.Layers
