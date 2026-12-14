import Manuscript.Skorokhod
import BLBC.Section8.Observable
import BLBC.Section8.Realization

/-! §10.1. Simultaneous realization on a fixed probability space.
Every sampled process is on the specified graph at its sampled centre. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

abbrev Ω := Process × unitInterval
def space (π : ProbabilityMeasure Process) : Measure Ω :=
  (π : Measure Process).prod volume
instance (π : ProbabilityMeasure Process) : IsProbabilityMeasure (space π) := by
  unfold space
  infer_instance

theorem coupled (hc : IsCompact Q) (hm : ∀ᵐ q ∂(m : Measure Pt), q ∈ Q)
    (ht : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π))
    (he : π.map Prod.fst = m) :
    ∃ (j : ℕ → ℕ) (q : ℕ → Ω → Pt), StrictMono j ∧
      (∀ n, MeasurePreserving (q n) (space π) (m : Measure Pt)) ∧
      ∀ᵐ z ∂space π, z.1.1 ∈ Q ∧ (∀ n, q n z ∈ Q) ∧
        Tendsto (fun n => raw (A (j n)) (D (j n)) (v (j n)) (q n z)) atTop (𝓝 z.1) := by
  have hq : ∀ᵐ ω ∂(π : Measure Process), ω.1 ∈ Q := by
    apply ae_of_ae_map (p := fun q => q ∈ Q) measurable_fst.aemeasurable
    rw [← ProbabilityMeasure.toMeasure_map,he]
    exact hm
  let _ := TopologicalSpace.metrizableSpaceMetric Process
  have : Nonempty Process := ⟨raw (A 0) (D 0) (v 0) 0⟩
  obtain ⟨j,Y,hj,hY,hlim⟩ := BLBC.Manuscript.Coupling.skorokhod ht
    (allowed_compact hc) (hq.mono fun _ h => ⟨h,mem_univ _⟩)
  let q := fun n => Prod.fst ∘ Y n
  have hmp (n) : MeasurePreserving (q n) (space π) (m : Measure Pt) := by
    refine ⟨measurable_fst.comp (hY n).1,?_⟩
    unfold q space
    rw [← Measure.map_map measurable_fst (hY n).1,(hY n).2,
      ← ProbabilityMeasure.toMeasure_map,law_center]
  have hraw (n) : ∀ᵐ z ∂space π, raw (A (j n)) (D (j n)) (v (j n)) (q n z) = Y n z := by
    let F := raw (A (j n)) (D (j n)) (v (j n))
    have hf : Measurable F := raw_meas _ _ _
    apply ae_of_ae_map (p := fun ω => F ω.1 = ω) (hY n).1.aemeasurable
    unfold space
    rw [(hY n).2,law_map]
    exact (ae_map_iff (p := fun y : Process => F y.1 = y) hf.aemeasurable
      (measurableSet_eq_fun (hf.comp measurable_fst) measurable_id)).2 (Filter.Eventually.of_forall fun _ => rfl)
  have hfirst : ∀ᵐ z ∂space π, z.1.1 ∈ Q := by
    apply ae_of_ae_map (p := fun w : Process => w.1 ∈ Q) measurable_fst.aemeasurable
    rw [space,Measure.map_fst_prod,measure_univ,one_smul]
    exact hq
  refine ⟨j,q,hj,hmp,?_⟩
  filter_upwards [hfirst,ae_all_iff.mpr hraw,hlim,
    ae_all_iff.mpr (fun n => (hmp n).quasiMeasurePreserving.ae hm)] with z hz hr hl hu
  exact ⟨hz,hu,hl.congr' (.of_forall fun n => (hr n).symm)⟩

theorem support_realization (hc : IsCompact Q) (hv : 0 < volume Q)
    (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (v : ℕ → Pt → Pt) :
    ∃ (m : ProbabilityMeasure Pt) (π : ProbabilityMeasure Process) (φ : ℕ → ℕ),
      (m : Measure Pt) = centers Q ∧ StrictMono φ ∧
      Tendsto (fun n => law m (A (φ n)) (D (φ n)) (v (φ n))) atTop (𝓝 π) ∧
      π.map Prod.fst = m ∧
      ∀ᵐ ω ∂(π : Measure Process), ω.1 ∈ Q ∧
        ∃ (j : ℕ → ℕ) (q : ℕ → Pt), Tendsto j atTop atTop ∧ (∀ n, q n ∈ Q) ∧
          Tendsto (fun n => raw (A (φ (j n))) (D (φ (j n))) (v (φ (j n))) (q n)) atTop (𝓝 ω) := by
  let m : ProbabilityMeasure Pt := ⟨centers Q,centers_prob hc hv⟩
  have hm : ∀ᵐ q ∂(m : Measure Pt), q ∈ Q := centers_mem hc
  obtain ⟨π,φ,hφ,ht,he⟩ := joint_subseq hc hm A D v
  obtain ⟨j,q,hj,_,h⟩ := coupled (A := A ∘ φ) (D := D ∘ φ) (v := v ∘ φ) hc hm ht he
  refine ⟨m,π,φ,rfl,hφ,ht,he,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hω
  obtain ⟨u,hu,hq,hl⟩ := hω.exists
  exact ⟨hu,j,(fun n => q n (ω,u)),hj.tendsto_atTop,hq,hl⟩

end
end BLBC.Sweep.Local.Manuscript
