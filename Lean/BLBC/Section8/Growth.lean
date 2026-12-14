import BLBC.Section8.Lemma81
import BLBC.Section8.Cocycle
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

lemma U_shift (i : Test) (h : Grid) (ω : Process) (x : Pt) :
    U i (shift h ω) x = U i ω (x + vector h) - U i ω (vector h) := rfl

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

lemma steps_ae (π : ProbabilityMeasure Process) (i : Test) (g : Grid) :
    ⇑(steps π i g) =ᵐ[(π : Measure Process)] (fun ω => U i ω (vector g)) :=
  (U_int π i _).coeFn_toL1

lemma steps_add (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))
    (i : Test) (g h : Grid) :
    steps π i (g+h) = steps π i g + op ht g (steps π i h) := by
  apply Lp.ext
  filter_upwards [steps_ae π i (g+h),Lp.coeFn_add (steps π i g) (op ht g (steps π i h)),
    steps_ae π i g,op_ae ht g (steps_ae π i h)] with ω h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.add_apply,h₃,h₄,Function.comp_apply,U_shift,vector_add,add_comm (vector h)]
  abel

lemma vector_nsmul (n : ℕ) (g : Grid) : vector (n • g) = (n:ℝ) • vector g := by
  induction n with
  | zero => simp [vector_zero]
  | succ n ih => rw [succ_nsmul,vector_add,ih,Nat.cast_succ,add_smul,one_smul]

def blow (i : Test) (ω : Process) (R : ℕ) (x : Pt) : ℝ :=
  (R:ℝ)⁻¹ * U i ω ((R:ℝ) • x)

def drift (G : Grid →+ Lp ℝ 1 (π : Measure Process)) (ω : Process) : Pt :=
  (G east ω,G north ω)

lemma drift_ae (G : Grid →+ Lp ℝ 1 (π : Measure Process)) (g : Grid) :
    ⇑(G g) =ᵐ[(π : Measure Process)] fun ω => evalGrad (drift G ω) (vector g) := by
  have he : g.1 • east + g.2 • north = g := by ext <;> simp [east,north]
  have hG : G g = (g.1:ℝ) • G east + (g.2:ℝ) • G north := by
    rw [Int.cast_smul_eq_zsmul ℝ,Int.cast_smul_eq_zsmul ℝ,← map_zsmul,← map_zsmul,← map_add,he]
  rw [hG]
  filter_upwards [Lp.coeFn_add ((g.1:ℝ) • G east) ((g.2:ℝ) • G north),
    Lp.coeFn_smul (g.1:ℝ) (G east),Lp.coeFn_smul (g.2:ℝ) (G north)] with ω h h₁ h₂
  simp only [h,Pi.add_apply,h₁,h₂,Pi.smul_apply,smul_eq_mul,evalGrad_apply,drift,vector]
  ring

theorem drift_limit (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))
    (i : Test) :
    ∃ G : Process → Pt, Measurable G ∧ ∀ g : Grid,
      TendstoInMeasure (π : Measure Process) (fun n ω => blow i ω n (vector g)) atTop
        (fun ω => evalGrad (G ω) (vector g)) := by
  obtain ⟨G,_,hG⟩ := cocycle_limit ht shift_zero shift_add (steps_add ht i)
  refine ⟨drift G,(Lp.stronglyMeasurable _).measurable.prodMk
    (Lp.stronglyMeasurable _).measurable,fun g => ?_⟩
  refine (tendstoInMeasure_of_tendsto_Lp (hG g)).congr (fun n => ?_) (drift_ae G g)
  filter_upwards [Lp.coeFn_smul (n:ℝ)⁻¹ (steps π i (n • g)),steps_ae π i (n • g)]
    with ω h h'
  rw [h,Pi.smul_apply,h',vector_nsmul]
  rfl

end
end BLBC.Sweep.Local

