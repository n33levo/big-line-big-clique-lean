import BLBC.Section9.RecoverProduct

/-!
# Transverse projection and the two endpoint laws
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

def project (p : Pt) (b : EndMark) : Pt := (b.1,transverse p.2 b.2)
def graphOf (a : Pt) (x : ℝ) : Pt := (x,lineHeight a x)
def original (ξ : Measure ℝ) (κ : VelocityKernel) (p : Pt) := (Λ ξ κ p).map (project p)
def model (ξ : Measure ℝ) (a : Pt) := ξ.map (graphOf a)

lemma project_meas (p : Pt) : Measurable (project p) := by unfold project transverse; fun_prop
lemma graphOf_meas (a : Pt) : Measurable (graphOf a) := by unfold graphOf lineHeight; fun_prop
lemma unpack_meas : Measurable unpack := by unfold unpack; fun_prop

instance (p : Pt) : IsProbabilityMeasure (original ξ κ p) :=
  ⟨by rw [original,Measure.map_apply (project_meas p) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
instance (a : Pt) : IsProbabilityMeasure (model ξ a) :=
  ⟨by rw [model,Measure.map_apply (graphOf_meas a) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

lemma original_fst (ξ : Measure ℝ) [IsProbabilityMeasure ξ]
    (κ : VelocityKernel) [IsMarkovKernel κ] (p : Pt) : (original ξ κ p).fst = ξ := by
  rw [original,Measure.fst,Measure.map_map measurable_fst (project_meas p)]
  exact Measure.fst_compProd ξ (lineKernel κ p)

lemma model_fst (ξ : Measure ℝ) (a : Pt) : (model ξ a).fst = ξ := by
  rw [model,Measure.fst,Measure.map_map measurable_fst (graphOf_meas a)]
  exact Measure.map_id

lemma original_meas (ξ : Measure ℝ) [IsProbabilityMeasure ξ]
    (κ : VelocityKernel) [IsMarkovKernel κ] : Measurable (original ξ κ) := by
  apply Measure.measurable_of_measurable_coe
  intro S hs
  let f := fun (z : Pt × ℝ) (w : Pt) => S.indicator (1 : Pt → ℝ≥0∞) (project z.1 (z.2,w))
  have hf : Measurable (Function.uncurry f) := (measurable_const.indicator hs).comp
    (show Measurable (fun z : (Pt × ℝ) × Pt => project z.1.1 (z.1.2,z.2)) by
      unfold project transverse; fun_prop)
  let g := fun z : Pt × ℝ => (z.2,line z.1 z.2)
  have hg : Measurable g := by unfold g line; fun_prop
  have h := Measurable.lintegral_kernel_prod_right (κ := κ.comap g hg) (f := f) hf
  simp only [Kernel.comap_apply] at h
  have he (p : Pt) : original ξ κ p S = ∫⁻ x, ∫⁻ w, f (p,x) w ∂κ (g (p,x)) ∂ξ := by
    rw [original,← lintegral_indicator_one hs,
      lintegral_map (f := S.indicator 1) (measurable_const.indicator hs) (project_meas p),Λ,
      Measure.lintegral_compProd (f := fun z => S.indicator 1 (project p z))
        ((measurable_const.indicator hs).comp (project_meas p))]
    rfl
  simp_rw [he]
  exact h.lintegral_prod_right

abbrev PairTest := Pt × Pt × Pt → ℝ≥0∞

def projected (ξ : Measure ℝ) (z : Pt × TwoMarks) : Pt × Pt :=
  (project (inverse ξ z.1) (unpack z.2.1), project (inverse ξ z.1) (unpack z.2.2))

def weighted (ξ : Measure ℝ) (F : PairTest) : EndpointTest := fun z =>
  twoTerms ξ (fun b => F (z.1,b)) (projected ξ z)

lemma weighted_meas (ξ : Measure ℝ) {F : PairTest} (hf : Measurable F) :
    Measurable (weighted ξ F) := by
  have hp : Measurable (projected ξ) := by
    unfold projected project transverse inverse unpack
    fun_prop
  exact ((jac_meas ξ).comp (hp.fst.fst.prodMk hp.snd.fst)).inv.mul
    ((hf.comp (measurable_fst.prodMk hp)).add
      (hf.comp (measurable_fst.prodMk (measurable_swap.comp hp))))

end
end BLBC.Sweep.Layers

