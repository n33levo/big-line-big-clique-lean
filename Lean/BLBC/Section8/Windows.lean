import BLBC.Section8.Conditional

/-!
# Reassembling the mean measure on the plane from translated cells
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Second

def translateView (h : Grid) (z : View) : View :=
  (z.1,vector h + z.2.1,z.2.2)

lemma translateView_cont (h : Grid) : Continuous (translateView h) := by
  unfold translateView
  fun_prop

lemma window_cover : (⋃ h, window h) = Set.univ :=
  Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr ⟨grid z,window_iff.mpr rfl⟩

lemma window_disjoint : Pairwise (Function.onFun Disjoint window) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj => hij ((window_iff.mp hi).symm.trans (window_iff.mp hj))

lemma window_sum {G : Pt → ℝ≥0∞} (hg : Measurable G) :
    (∑' h : Grid, ∫⁻ z, G (vector h + z) ∂(uniform : Measure Pt)) = ∫⁻ z, G z := by
  have h := lintegral_iUnion (μ := volume) window_meas window_disjoint G
  rw [window_cover,Measure.restrict_univ] at h
  rw [h]
  apply tsum_congr
  intro i
  have he := (translated_preserves (vector i)).restrict_preimage (window_meas i)
  have hp : translated (vector i) ⁻¹' window i = unitCell := by
    ext z
    simp [window,translated]
  rw [hp] at he
  exact (lintegral_congr (μ := (uniform : Measure Pt)) fun z =>
    congrArg G (add_comm (vector i) z)).trans (he.lintegral_comp hg)

variable {F : View → ℝ≥0∞}

lemma target_integral (hf : Measurable F) (Q : Set Pt) (ν : Measure PairData) :
    (∫⁻ z, F z ∂target Q ν) =
      (volume Q)⁻¹ * ∫⁻ d in over Q, ∫⁻ z, F (assemble (d,z)) ∂(uniform : Measure Pt) ∂ν := by
  rw [target,lintegral_smul_measure,smul_eq_mul,lintegral_map hf assemble_cont.measurable,
    lintegral_prod (fun s => F (assemble s)) (hf.comp assemble_cont.measurable).aemeasurable]

theorem target_windows (hf : Measurable F) (Q : Set Pt) (ν : Measure PairData) :
    (∑' h, ∫⁻ z, F (translateView h z) ∂target Q ν) =
      (volume Q)⁻¹ * ∫⁻ d in over Q, ∫⁻ z, F (assemble (d,z)) ∂volume ∂ν := by
  have hm (h : Grid) : Measurable (fun z => F (translateView h z)) :=
    hf.comp (translateView_cont h).measurable
  have he (h : Grid) := target_integral (hm h) Q ν
  simp_rw [he]
  rw [ENNReal.tsum_mul_left]
  have hi (h : Grid) : Measurable (fun d =>
      ∫⁻ z, F (translateView h (assemble (d,z))) ∂(uniform : Measure Pt)) :=
    ((hm h).comp assemble_cont.measurable).lintegral_prod_right'
  rw [← lintegral_tsum (fun h => (hi h).aemeasurable)]
  congr 1
  exact lintegral_congr fun d =>
    window_sum (G := fun z => F (assemble (d,z)))
      ((hf.comp assemble_cont.measurable).comp measurable_prodMk_left)

end
end BLBC.Sweep.Local

