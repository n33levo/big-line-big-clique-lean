import Paper.TestSquares

/-! Lemma 11.1, p. 22. Identify the weak derivatives by distributional
testing, including their values on each translated smoothing kernel. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset Spatial Manuscript Jacobian.Paper
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 3500
attribute [local instance] Jacobian.Manuscript.haar
variable {π : ProbabilityMeasure Process} {ω : Process} {i : Test} {b : Bool}
  {f : Pt → ℝ} {C : ℝ≥0}
open Jacobian.Paper renaming coord → gradComp


theorem distribution {F : ℕ → Pt → ℝ} (b : Bool) (hF : ∀ n, LipschitzWith C (F n))
    {c : ℝ} (hsq : ∀ d g, Tendsto (fun n => ∫ x in smallCell d g, gradComp b (F n) x)
      atTop (𝓝 (volume.real (smallCell d g) * c)))
    {a : Pt → ℝ} (ha : Integrable a) :
    Tendsto (fun n => ∫ x, a x * gradComp b (F n) x) atTop (𝓝 ((∫ x, a x) * c)) := by
  let D := C + ‖c‖₊
  let u := fun n x => gradComp b (F n) x - c
  have hu (n) : Measurable (u n) := (coord_meas _ _).sub measurable_const
  have hb (n x) : ‖u n x‖ ≤ D :=
    (norm_sub_le _ _).trans (add_le_add_left (coord_bd b (hF n) x) _)
  have ht (d g) : Tendsto (fun n => ∫ x in smallCell d g, u n x) atTop (𝓝 0) := by
    have ht := (hsq d g).sub_const (volume.real (smallCell d g) * c)
    rw [sub_self] at ht
    refine ht.congr' (.of_forall fun n => ?_)
    dsimp only [u]
    rw [integral_sub (coord_on (hF n) b (small_finite d g))
      (integrableOn_const (C := c) (small_finite d g)),setIntegral_const,smul_eq_mul]
  rw [← integral_mul_const]
  refine Jacobian.Paper.extend (g := fun _ => c) (C := D) (fun _ => coord_meas _ _) measurable_const
    (fun n x => (coord_bd b (hF n) x).trans (le_add_of_nonneg_right (norm_nonneg c)))
    (fun _ => le_add_of_nonneg_left C.coe_nonneg) ?_ ha
  intro ψ hs hψ
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hψ (by simp)
  have hi := hψ.continuous.integrable_of_hasCompactSupport (μ := volume) hs
  have h := (test_squares hu hb ht hK hs).add_const (∫ x, ψ x * c)
  rw [zero_add] at h
  refine h.congr' (.of_forall fun n => ?_)
  rw [← integral_add (hi.mul_bdd (hu n).aestronglyMeasurable (.of_forall (hb n))) (hi.mul_const c)]
  simp only [u,← mul_add,sub_add_cancel]

open Jacobian.Manuscript

lemma moll_component (hf : LipschitzWith C f) (b : Bool) {c : ℝ}
    (ht : ∀ a : Pt → ℝ, Integrable a → (∫ y, a y * gradComp b f y) = (∫ y, a y) * c)
    (n : ℕ) (x : Pt) : gradComp b (moll n f) x = c := by
  have he : gradComp b (moll n f) x = moll n (gradComp b f) x := by
    cases b
    · exact part_moll hf (v := (0,1)) (by simp [Prod.norm_def]) n x
    · exact part_moll hf (v := (1,0)) (by simp [Prod.norm_def]) n x
  have hp := volume.measurePreserving_sub_left x
  have ht' := ht _ (hp.integrable_comp_of_integrable (k_int n))
  have hm : ∀ {a : Pt → ℝ}, Integrable a → (∫ y, a (x-y)) = ∫ y, a y := by
    intro a ha
    have hm := integral_map hp.measurable.aemeasurable
      (show AEStronglyMeasurable a (volume.map fun y => x-y) by
        rw [hp.map_eq]; exact ha.aestronglyMeasurable)
    rw [hp.map_eq] at hm
    exact hm.symm
  have hi : Integrable (fun y => k n y * gradComp b f (x-y)) :=
    (k_int n).mul_bdd ((coord_meas b f).comp hp.measurable).aestronglyMeasurable
      (.of_forall fun y => coord_bd b hf (x-y))
  rw [he,moll_eq,← hm hi]
  simpa only [Function.comp_apply,sub_sub_cancel,hm (k_int n),k_sum,one_mul] using ht'

lemma affine (hf : LipschitzWith C f) (h0 : f 0 = 0) (v : Pt)
    (ht : ∀ b (a : Pt → ℝ), Integrable a → (∫ y, a y * gradComp b f y) =
      (∫ y, a y) * (if b then v.1 else v.2)) (x : Pt) : f x = evalGrad v x := by
  have he (n : ℕ) (z : Pt) : fderiv ℝ (moll n f) z = evalGrad v := by
    have ha : fderiv ℝ (moll n f) z (1,0) = v.1 := moll_component hf true (ht true) n z
    have hb : fderiv ℝ (moll n f) z (0,1) = v.2 := moll_component hf false (ht false) n z
    apply ContinuousLinearMap.ext
    intro w
    conv_lhs => arg 2; rw [show w = w.1 • ((1,0):Pt) + w.2 • ((0,1):Pt) by ext <;> simp]
    rw [map_add,map_smul,map_smul,ha,hb,evalGrad_apply]
    simp only [smul_eq_mul]; ring
  have eq (n) : moll n f x - evalGrad v x = moll n f 0 := by
    have hd := (moll_smooth hf.continuous n).differentiable (by simp)
    have h : ∀ z, fderiv ℝ (fun y => moll n f y - evalGrad v y) z = 0 := fun z => by
      change fderiv ℝ (moll n f - ⇑(evalGrad v)) z = 0
      rw [((hd z).hasFDerivAt.sub (evalGrad v).hasFDerivAt).fderiv,he,sub_self]
    simpa only [Pi.sub_apply,map_zero,sub_zero] using
      is_const_of_fderiv_eq_zero (hd.sub (evalGrad v).differentiable) h x 0
  have h := tendsto_nhds_unique ((moll_lim hf.continuous x).sub_const (evalGrad v x))
    ((moll_lim hf.continuous 0).congr' (.of_forall fun n => (eq n).symm))
  exact sub_eq_zero.mp (h.trans h0)

end
end BLBC.Sweep.Local.Paper
