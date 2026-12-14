import BLBC.Section8.Linear
/-! Integrated gradient components of the potentials. Use the two
opposite face integrals as the weak derivative on a cell. -/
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

def axisDir (b : Bool) := if b then east else north
lemma axis_norm (b : Bool) : ‖vector (axisDir b)‖ = 1 := by
  cases b <;> simp [axisDir,east,north,vector,Prod.norm_def]

def face (i : Test) (b : Bool) (g : Grid) (ω : Process) :=
  ∫ t in Set.Icc (0:ℝ) 1, U i ω (t • vector (axisDir (!b)) + vector g)

def flux (i : Test) (b : Bool) (ω : Process) :=
  face i b (axisDir b) ω - face i b 0 ω

lemma face_int (i : Test) (b : Bool) (g : Grid) (ω : Process) :
    IntegrableOn (fun t : ℝ => U i ω (t • vector (axisDir (!b)) + vector g))
      (Set.Icc 0 1) := by
  apply Continuous.integrableOn_Icc
  fun_prop

lemma face_const (c : ℝ) : (∫ _t in Set.Icc (0:ℝ) 1, c) = c := by
  simp [Real.volume_real_Icc]

lemma face_err (i : Test) (b : Bool) (g : Grid) (ω : Process) :
    |face i b g ω - U i ω (vector g)| ≤ bound i := by
  let F := fun t : ℝ => U i ω (t • vector (axisDir (!b)) + vector g)
  let u := U i ω (vector g)
  have hf : IntegrableOn F (Set.Icc 0 1) := face_int _ _ _ _
  change |(∫ t in Set.Icc (0:ℝ) 1, F t) - u| ≤ _
  rw [← face_const u,← integral_sub hf (integrable_const _),← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono_ae (hf.sub (integrable_const _)).norm (integrable_const (bound i : ℝ)) ?_).trans_eq
    (face_const _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  apply ((U_lip i ω).norm_sub_le (t • vector (axisDir (!b)) + vector g) (vector g)).trans
  rw [add_sub_cancel_right,norm_smul,axis_norm,mul_one,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right (bound i).coe_nonneg ht.2

lemma face_meas (i : Test) (b : Bool) (g : Grid) : Measurable (face i b g) := by
  let F := fun z : Process × ℝ =>
    U i z.1 (z.2 • vector (axisDir (!b)) + vector g)
  have hu : Continuous (fun ω : Process => U i ω) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd.snd)
  have hf : Continuous F := (hu.comp continuous_fst).eval
    ((continuous_snd.smul continuous_const).add continuous_const)
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Icc (0:ℝ) 1))).measurable

lemma face_integrable (π : ProbabilityMeasure Process) (i : Test) (b : Bool) (g : Grid) :
    Integrable (face i b g) (π : Measure Process) := by
  refine Integrable.of_bound (face_meas i b g).aestronglyMeasurable
    ((bound i:ℝ) + (bound i:ℝ) * ‖vector g‖) (.of_forall fun ω => ?_)
  have h := (U_lip i ω).norm_sub_le (vector g) 0
  rw [U_zero,sub_zero,sub_zero] at h
  exact (norm_le_norm_sub_add (face i b g ω) (U i ω (vector g))).trans
    (add_le_add (by rw [Real.norm_eq_abs]; exact face_err _ _ _ _) h)

lemma flux_int (π : ProbabilityMeasure Process) (i : Test) (b : Bool) :
    Integrable (flux i b) (π : Measure Process) :=
  (face_integrable π i b _).sub (face_integrable π i b _)

lemma face_shift (i : Test) (b : Bool) (g h : Grid) (ω : Process) :
    face i b g (shift h ω) = face i b (g+h) ω - U i ω (vector h) := by
  simp only [face,U_shift,vector_add,add_assoc]
  rw [← vector_add,integral_sub (face_int i b (g+h) ω) (integrable_const _),face_const]

lemma flux_shift (i : Test) (b : Bool) (g : Grid) (ω : Process) :
    flux i b (shift g ω) = face i b (g + axisDir b) ω - face i b g ω := by
  rw [flux,face_shift,face_shift,zero_add,add_comm (axisDir b)]
  ring

end
end BLBC.Sweep.Local.Manuscript
