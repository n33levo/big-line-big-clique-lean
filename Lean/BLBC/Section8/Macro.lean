import BLBC.Section8.Resample

/-!
# The macroscopic mean, with the sampled center restricted to Q
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Second BoundedContinuousFunction

def compactify (b : EndMark) : CompactMark := (unitCoord b.1,b.2.1,b.2.2)
def assemble (s : Sample) : View := (s.1.1,s.2,compactify s.1.2.1,compactify s.1.2.2)
def zone (Q : Set Pt) : Set Sample := over Q ×ˢ Set.univ

def target (Q : Set Pt) (μ : Measure PairData) :=
  (volume Q)⁻¹ • (((μ.restrict (over Q)).prod (uniform : Measure Pt)).map assemble)

def scaledMean (Q : Set Pt) (n : ℕ) (μ : FiniteMeasure PairData) :=
  (volume Q)⁻¹ • (((resample n μ : Measure Sample).restrict (zone Q)).map assemble)

lemma compactify_cont : Continuous compactify :=
  (unitCoord_cont.comp continuous_fst).prodMk
    ((continuous_coe_real_ereal.comp continuous_snd.fst).prodMk
      (continuous_coe_real_ereal.comp continuous_snd.snd))

lemma assemble_cont : Continuous assemble :=
  continuous_fst.fst.prodMk (continuous_snd.prodMk
    ((compactify_cont.comp continuous_fst.snd.fst).prodMk
      (compactify_cont.comp continuous_fst.snd.snd)))

variable {N : ℕ → ℕ} {μ : FiniteMeasure PairData} {ρ : ℕ → FiniteMeasure PairData}
  {Q : Set Pt}

lemma zone_meas (hQ : MeasurableSet Q) : MeasurableSet (zone Q) :=
  (over_meas hQ).prod MeasurableSet.univ

lemma zone_null (hz : (μ : Measure PairData) (frontier (over Q)) = 0) :
    (μ.prod uniform.toFiniteMeasure : Measure Sample) (frontier (zone Q)) = 0 := by
  have he (S : Set PairData) : S ×ˢ (Set.univ : Set Pt) = Prod.fst ⁻¹' S := by
    ext s
    simp
  rw [zone,he]
  apply measure_mono_null (continuous_fst.frontier_preimage_subset (over Q))
  rw [← he,FiniteMeasure.toMeasure_prod,Measure.prod_prod,hz,zero_mul]

lemma value_smul {E : Type} [MeasurableSpace E] (μ : Measure E) (c : ℝ≥0∞) (F : E → ℝ) :
    value (c • μ) F = c * value μ F := lintegral_smul_measure _ _

theorem scaled_limit (hn : Tendsto N atTop atTop) (ht : Tendsto ρ atTop (𝓝 μ))
    (hQ : MeasurableSet Q) (hv : 0 < volume Q)
    (hz : (μ : Measure PairData) (frontier (over Q)) = 0)
    (F : View →ᵇ ℝ) (hp : ∀ z, 0 ≤ F z) :
    Tendsto (fun n => value (scaledMean Q (N n) (ρ n)) F) atTop
      (𝓝 (value (target Q (μ : Measure PairData)) F)) := by
  let _ := TopologicalSpace.metrizableSpaceMetric View
  have hr := restrict_limit (resample_limit hn ht) (zone_meas hQ) (zone_null hz)
  have ha := (FiniteMeasure.continuous_map assemble_cont).continuousAt.tendsto.comp hr
  have hi := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ha F
  have hv' (ν : FiniteMeasure View) : value (ν : Measure View) F =
      ENNReal.ofReal (∫ x, F x ∂(ν : Measure View)) :=
    value_integral _ (F.integrable _) hp
  simp only [scaledMean,target,value_smul,Measure.restrict_prod_eq_prod_univ]
  apply ENNReal.Tendsto.const_mul _ (.inr (ENNReal.inv_ne_top.mpr hv.ne'))
  have ht' := ENNReal.tendsto_ofReal hi
  simp only [← hv'] at ht'
  exact ht'

end
end BLBC.Sweep.Local

