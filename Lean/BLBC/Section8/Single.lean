import BLBC.Section8.Macro

/-!
# A single pair observed from a uniform center
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Second

def single (F : View → ℝ≥0∞) (n : ℕ) (d : PairData) (q : Pt) :=
  unitCell.indicator (fun z => F (q,z,compactify d.2.1,compactify d.2.2)) (zoom n d.1 q)

def integrand (F : View → ℝ≥0∞) (n : ℕ) (Q : Set Pt) (s : Sample) :=
  (zone Q).indicator (F ∘ assemble) (relocate n s)

variable {F : View → ℝ≥0∞} {n : ℕ} {Q : Set Pt}

lemma single_meas (hf : Measurable F) (n : ℕ) (d : PairData) : Measurable (single F n d) := by
  have he : single F n d = (zoom n d.1 ⁻¹' unitCell).indicator
      (fun q => F (q,zoom n d.1 q,compactify d.2.1,compactify d.2.2)) := by
    funext q
    by_cases h : zoom n d.1 q ∈ unitCell <;> simp [single,h]
  rw [he]
  exact (hf.comp (measurable_id.prodMk ((zoom_cont n d.1).measurable.prodMk
    measurable_const))).indicator (cell_meas.preimage (zoom_cont _ _).measurable)

lemma integrand_meas (hf : Measurable F) (n : ℕ) (hQ : MeasurableSet Q) :
    Measurable (integrand F n Q) :=
  ((hf.comp assemble_cont.measurable).indicator (zone_meas hQ)).comp (relocate_cont n).measurable

theorem single_mean (hf : Measurable F) (hn : 0 < n) (hQ : MeasurableSet Q) (d : PairData) :
    (∫⁻ q, single F n d q ∂centers Q) = (volume Q)⁻¹ * (((n:ℝ≥0∞)^2)⁻¹ *
      ∫⁻ z, integrand F n Q (d,z) ∂(uniform : Measure Pt)) := by
  let G := fun z => F (assemble (relocate n (d,z)))
  have hg : Measurable G :=
    ((hf.comp assemble_cont.measurable).comp (relocate_cont n).measurable).comp
      measurable_prodMk_left
  have he (q : Pt) : single F n d q = unitCell.indicator G (zoom n d.1 q) := by
    by_cases h : zoom n d.1 q ∈ unitCell <;>
      simp [single,h,G,assemble,relocate,unzoom_zoom hn]
  have hu (z : Pt) : integrand F n Q (d,z) = (unzoom n d.1 ⁻¹' Q).indicator G z := by
    by_cases h : unzoom n d.1 z ∈ Q
    · rw [integrand,indicator_of_mem (show relocate n (d,z) ∈ zone Q from
        ⟨h,Set.mem_univ _⟩),indicator_of_mem (show z ∈ unzoom n d.1 ⁻¹' Q from h)]
      rfl
    · rw [integrand,indicator_of_notMem (show relocate n (d,z) ∉ zone Q from fun e => h e.1),
        indicator_of_notMem (show z ∉ unzoom n d.1 ⁻¹' Q from h)]
  simp_rw [he,hu]
  rw [← lintegral_map (hg.indicator cell_meas) (zoom_cont _ _).measurable,zoom_law hn,
    lintegral_smul_measure,lintegral_smul_measure,smul_eq_mul,smul_eq_mul,
    lintegral_indicator cell_meas,Measure.restrict_restrict cell_meas]
  change _ = _ * (_ * ∫⁻ z in unitCell, (unzoom n d.1 ⁻¹' Q).indicator G z)
  have hm := hQ.preimage (unzoom_cont n d.1).measurable
  rw [lintegral_indicator hm,Measure.restrict_restrict hm,Set.inter_comm]

lemma sample_lintegral {E ι : Type} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    (hn : 0 < n) (S : Finset ι) (f : ι → E) (g : E → ℝ≥0∞) :
    (∫⁻ x, g x ∂(sample n S f : Measure E)) =
      ((n:ℝ≥0∞)^2)⁻¹ * ∑ i ∈ S, g (f i) := by
  simp only [sample,FiniteMeasure.toMeasure_mk,lintegral_smul_measure,
    lintegral_finsetSum_measure,lintegral_dirac,ENNReal.smul_def,smul_eq_mul,
    ENNReal.coe_inv (by positivity : (n:ℝ≥0)^2 ≠ 0),ENNReal.coe_pow,ENNReal.coe_natCast]

end
end BLBC.Sweep.Local

