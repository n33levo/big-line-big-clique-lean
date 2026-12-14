import BLBC.Section7.Substitution

/-!
# The conditional velocity law at a line

Use a Markov kernel at every physical position. The two samples
from the line are conditionally independent given the parameter.
The factor `jac` vanishes at reversed or equal abscissas.
-/
namespace BLBC.Sweep.Second
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

abbrev VelocityKernel := Kernel Pt Pt
abbrev Marks := EndMark × EndMark

def lineKernel (κ : VelocityKernel) (p : Pt) : Kernel ℝ Pt :=
  κ.comap (fun x => (x,line p x)) (measurable_id.prodMk (line_cont p).measurable)

instance (κ : VelocityKernel) [IsMarkovKernel κ] (p : Pt) : IsMarkovKernel (lineKernel κ p) := by
  unfold lineKernel
  infer_instance

def Λ (ξ : Measure ℝ) (κ : VelocityKernel) (p : Pt) : Measure EndMark := ξ ⊗ₘ lineKernel κ p

instance (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (κ : VelocityKernel)
    [IsMarkovKernel κ] (p : Pt) : IsProbabilityMeasure (Λ ξ κ p) := by
  unfold Λ
  infer_instance

def positions (q x : Pt) := weave x (heights x q)

def average (κ : VelocityKernel) (G : Endpoints → ℝ≥0∞) (s : Pt × Pt) :=
  ∫⁻ v, G (weave s v) ∂(κ s.1).prod (κ s.2)

def conditional (ξ : Measure ℝ) (κ : VelocityKernel) (F : PairData → ℝ≥0∞) (q x : Pt) :=
  let s := positions (inverse ξ q) x
  ∫⁻ v, F (q,weave x v) ∂(κ s.1).prod (κ s.2)

def pairDensity (ξ : Measure ℝ) (F : PairData → ℝ≥0∞) (q : Pt) (b : Marks) :=
  jac ξ (b.1.1,b.2.1) * F (q,b)

def mean (ξ : Measure ℝ) (κ : VelocityKernel) (F : PairData → ℝ≥0∞) (q : Pt) :=
  let law := Λ ξ κ (inverse ξ q)
  ∫⁻ b, pairDensity ξ F q b ∂law.prod law

variable {ξ : Measure ℝ} {κ : VelocityKernel} [IsMarkovKernel κ]
  {F : PairData → ℝ≥0∞} {G : Endpoints → ℝ≥0∞}

lemma average_meas (κ : VelocityKernel) [IsMarkovKernel κ] (hg : Measurable G) :
    Measurable (average κ G) := by
  have h := Measurable.lintegral_kernel_prod_right (κ := κ ∥ₖ κ)
    (f := fun s v => G (weave s v)) (hg.comp weave_meas)
  simp only [Kernel.parallelComp_apply] at h
  exact h

lemma positions_meas (ξ : Measure ℝ) :
    Measurable (fun z : Pt × Pt => positions (inverse ξ z.1) z.2) := by
  unfold positions inverse weave heights line
  fun_prop

lemma conditional_meas (ξ : Measure ℝ) (κ : VelocityKernel) [IsMarkovKernel κ]
    (hf : Measurable F) : Measurable (Function.uncurry (conditional ξ κ F)) := by
  have h := Measurable.lintegral_kernel_prod_right
    (κ := (κ ∥ₖ κ).comap _ (positions_meas ξ))
    (f := fun z v => F (z.1,weave z.2 v)) (by unfold Function.uncurry weave; fun_prop)
  simp only [Kernel.comap_apply,Kernel.parallelComp_apply] at h
  exact h

lemma jac_meas (ξ : Measure ℝ) : Measurable (jac ξ) := by unfold jac; fun_prop

lemma density_meas (ξ : Measure ℝ) (q : Pt) (hf : Measurable F) :
    Measurable (pairDensity ξ F q) :=
  ((jac_meas ξ).comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
    (hf.comp measurable_prodMk_left)

lemma mean_eq [IsProbabilityMeasure ξ] (κ : VelocityKernel) [IsMarkovKernel κ]
    (q : Pt) (hf : Measurable F) :
    mean ξ κ F q = ∫⁻ x, jac ξ x * conditional ξ κ F q x ∂ξ.prod ξ := by
  unfold mean Λ
  rw [double_sample _ _ (density_meas _ _ hf)]
  apply lintegral_congr
  intro x
  unfold lineKernel conditional
  dsimp only
  rw [Kernel.comap_apply,Kernel.comap_apply,← lintegral_const_mul' _ _ (show jac ξ x ≠ ∞ from
    ENNReal.ofReal_ne_top)]
  rfl

lemma mean_meas [IsProbabilityMeasure ξ] (κ : VelocityKernel) [IsMarkovKernel κ]
    (hf : Measurable F) : Measurable (mean ξ κ F) := by
  rw [show mean ξ κ F = _ from funext (fun q => mean_eq (ξ := ξ) κ q hf)]
  exact Measurable.lintegral_prod_right
    (((jac_meas ξ).comp measurable_snd).mul (conditional_meas ξ κ hf))

end
end BLBC.Sweep.Second
