import Proof.Measures
import BLBC.Section8.Spatial

/-! Page 21. Read (11.2) simultaneously for M, H and T. All projections
retain the same observation radius as the locally uniform limit (11.3).
The factors on the right are the respective cell intensities. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1700000


def marks (z : Details) : Both := (z.1,z.2.1)
def intensityM (ν : Measure Details) := ν.map marks

lemma product_map {Y : Type} [MeasurableSpace Y] (ν : Measure Details) [IsFiniteMeasure ν]
    {f : Details → Y} (hf : Measurable f) :
    ((volume : Measure Pt).prod ν).map (Prod.map id f) = volume.prod (ν.map f) := by
  rw [← Measure.map_prod_map _ _ measurable_id hf,Measure.map_id]

lemma restrict_blocked (ν : Measure Details) [IsFiniteMeasure ν] :
    ((volume : Measure Pt).prod ν).restrict hiddenSet = volume.prod (ν.restrict markedHidden) := by
  have hs : hiddenSet = (Set.univ : Set Pt) ×ˢ markedHidden := by
    ext z
    simp [hiddenSet]
  rw [hs,← Measure.prod_restrict,Measure.restrict_univ]

def ScaledThree (ω : Process) (φ : ℕ → ℕ) (ν : Measure Details) : Prop :=
  Vague (fun k => M (scaled ω (φ k).factorial)) (volume.prod (intensityM ν)) ∧
  Vague (fun k => H (scaled ω (φ k).factorial)) (volume.prod (hiddenCount ν)) ∧
  Vague (fun k => T (scaled ω (φ k).factorial)) (volume.prod (tripleCount ν))

theorem equation_11_2 {ω : Process} {ν : Measure Details} [IsFiniteMeasure ν]
    {φ : ℕ → ℕ} (h : OnPlane ω φ ν) : ScaledThree ω φ ν := by
  obtain ⟨hm,hh,ht⟩ := three_limits (m := fun k => scaled ω (φ k).factorial)
    (μ := volume.prod ν) h
  have e₁ : M (volume.prod ν) = volume.prod (intensityM ν) :=
    product_map ν (show Measurable marks from measurable_fst.prodMk measurable_snd.fst)
  have e₂ : H (volume.prod ν) = volume.prod (hiddenCount ν) := by
    rw [H,restrict_blocked]
    exact product_map _ pairAbscissas_cont.measurable
  have e₃ : T (volume.prod ν) = volume.prod (tripleCount ν) := by
    rw [T,restrict_blocked]
    exact product_map _ tripleAbscissas_cont.measurable
  rw [e₁] at hm
  rw [e₂] at hh
  rw [e₃] at ht
  exact ⟨hm,hh,ht⟩

end
end BLBC.Sweep.Local.AsWritten
