import BLBC.Section9.Coefficients
import Mathlib.Topology.Compactness.Lindelof

/-!
# From sampling regions to the full open set of parameters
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


lemma cover_open {P : Pt → Prop} {U : Set Pt} (hu : IsOpen U)
    (h : ∀ Q : Set Pt, IsCompact Q → 0 < volume Q → Convex ℝ Q → Q ⊆ U →
      ∀ᵐ q ∂volume.restrict Q, P q) :
    ∀ᵐ q ∂(volume : Measure Pt), q ∈ U → P q := by
  have hv : ∀ x ∈ U, ∃ r > 0, closedBall x r ⊆ U :=
    fun x hx => nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
  choose r hr hsub using hv
  obtain ⟨s,hs,hcov⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_nhds_subcover'
    (fun x hx => closedBall x (r x hx)) (fun x hx => closedBall_mem_nhds _ (hr x hx))
  have hall : ∀ᵐ q ∂(volume : Measure Pt), ∀ x ∈ s, q ∈ closedBall x.val (r x.val x.2) → P q := by
    apply (ae_ball_iff hs).mpr
    intro x _
    apply (ae_restrict_iff' measurableSet_closedBall).mp
    exact h _ (isCompact_closedBall _ _) (measure_closedBall_pos _ _ (hr _ x.2))
      (convex_closedBall _ _) (hsub _ x.2)
  filter_upwards [hall] with q hq
  intro hu'
  obtain ⟨x,hx,hmem⟩ := Set.mem_iUnion₂.mp (hcov hu')
  exact hq x hx hmem

def momentMap (ξ : Measure ℝ) : Pt →ₗ[ℝ] Pt :=
  Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![1,meanX ξ;meanX ξ,momentXX ξ]

lemma linear_ae {ξ : Measure ℝ} (hd : 0 < detA ξ) {P : Pt → Prop}
    (h : ∀ᵐ q ∂(volume : Measure Pt), P q) :
    ∀ᵐ p ∂(volume : Measure Pt), P (linear ξ p) := by
  let _ : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have he : linear ξ = ⇑(momentMap ξ) := by
    funext p
    rw [momentMap,Matrix.toLin_finTwoProd_apply]
    ext <;> simp only [linear] <;> ring
  have hd' : LinearMap.det (momentMap ξ) = detA ξ := by
    rw [momentMap,LinearMap.det_toLin,Matrix.det_fin_two_of,detA]
    ring
  rw [he]
  apply ae_of_ae_map (momentMap ξ).continuous_of_finiteDimensional.measurable.aemeasurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hd' ▸ hd.ne' : LinearMap.det (momentMap ξ) ≠ 0)]
  exact h.filter_mono (Measure.ae_smul_measure_le _)

def AffineLaw (ξ : Measure ℝ) (κ : VelocityKernel) (f : Pt → Pt) :=
  ∀ᵐ p ∂(volume : Measure Pt), p ∈ domain →
    ∀ᵐ x ∂ξ, ∀ᵐ w ∂κ (x,line p x), transverse p.2 w = lineHeight (f p) x


end
end BLBC.Sweep.Layers
