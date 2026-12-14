import Proof.Equality
import BLBC.Section9.Domain
import Manuscript.AffineLaw

/-! Page 30. Recognize support on an affine graph by testing the
collinearity of three independent samples. Choose a graph only after
passing to the original law at almost every centre. -/
namespace BLBC.Sweep.Layers.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Local Second Spatial ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1400000

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {Q : Set Pt} {π : ProbabilityMeasure Process}

def collinear (t : (Pt × Pt) × Pt) : Prop :=
  (t.1.2.1-t.1.1.1)*(t.2.2-t.1.1.2) = (t.1.2.2-t.1.1.2)*(t.2.1-t.1.1.1)

def triples (m : Measure Pt) : Prop :=
  ∀ᵐ t ∂(m.prod m).prod m, collinear t

lemma triples_meas (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (κ : VelocityKernel)
    [IsMarkovKernel κ] : MeasurableSet {p | triples (original ξ κ p)} := by
  have hm : MeasurableSet {t : Pt × (Pt × Pt) × Pt | collinear t.2} := by
    unfold collinear
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  let k := projKernel ξ κ
  have h := measurable_kernel_ae (k := (k ×ₖ k) ×ₖ k) (P := fun _ t => collinear t) hm
  simp_rw [Kernel.prod_apply] at h
  exact h

lemma model_triples (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (a : Pt) :
    triples (model ξ a) := by
  have h := on_model ξ a
  have h' := (Measure.quasiMeasurePreserving_fst.ae h).and
    (Measure.quasiMeasurePreserving_snd.ae h)
  unfold triples
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h',
    Measure.quasiMeasurePreserving_snd.ae h] with t h₁ h₂
  unfold collinear
  rw [h₁.1,h₁.2,h₂]
  unfold lineHeight
  ring

lemma affine_of_triples {m : Measure Pt} [IsProbabilityMeasure m] (he : m.fst = ξ)
    (ht : triples m) : ∃ a, ∀ᵐ z ∂m, z.2 = lineHeight a z.1 := by
  obtain ⟨⟨x,y⟩,hne,h⟩ := ((independent_x he).and (Measure.ae_ae_of_ae_prod ht)).exists
  have hne' : y.1 - x.1 ≠ 0 := sub_ne_zero.mpr hne.symm
  refine ⟨fit (x,y),?_⟩
  filter_upwards [h] with z hz
  change (y.1-x.1)*(z.2-x.2) = (y.2-x.2)*(z.1-x.1) at hz
  simp only [lineHeight,fit,through]
  field_simp
  linarith only [hz]

variable (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1)
  (hc : (π : Measure Process).map Prod.fst = Local.centers Q) (hQ : MeasurableSet Q)
  (ha : Local.average π = target Q (pairLaw ξ κ))
  (hp : ∀ᵐ ω ∂(π : Measure Process), pairCount (component π ω) = gapProduct ξ (intensityScale ξ)
    ∧ OnLine ξ ω (component π ω))


include hξ hc hQ ha hp in
lemma triples_on_region (hfin : volume Q ≠ ∞) :
    ∀ᵐ q ∂volume.restrict Q, triples (original ξ κ (inverse ξ q)) := by
  have h : ∀ᵐ q ∂Local.centers Q, triples (original ξ κ (inverse ξ q)) := by
    rw [← hc]
    apply (ae_map_iff measurable_fst.aemeasurable
      ((triples_meas ξ κ).preimage (show Measurable (inverse ξ) by unfold inverse; fun_prop))).mpr
    filter_upwards [AsWritten.transfer_law hξ hc hQ ha hp] with ω hω
    obtain ⟨a,e⟩ := hω
    rw [e]
    exact model_triples ξ a
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr hfin)).mp h

theorem equation_12_1 (hd : 0 < detA ξ)
    (h : ∀ Q : Set Pt, IsCompact Q → 0 < volume Q → Convex ℝ Q → Q ⊆ linear ξ '' domain →
      ∀ᵐ q ∂volume.restrict Q, triples (original ξ κ (inverse ξ q))) :
    BLBC.Manuscript.Eq121 ξ κ := by
  apply (ae_restrict_iff' domain_open.measurableSet).mpr
  filter_upwards [linear_ae hd (cover_open (region_open hd) h)] with p hp'
  intro hdom
  have ht := hp' (Set.mem_image_of_mem _ hdom)
  rw [inverse_left hd] at ht
  obtain ⟨a,he⟩ := affine_of_triples (original_fst ξ κ p) ht
  refine ⟨a.2,a.1,?_⟩
  filter_upwards [ae_of_ae_map (project_meas p).aemeasurable he] with z hz
  exact hz.trans (add_comm _ _)

end
end BLBC.Sweep.Layers.AsWritten
