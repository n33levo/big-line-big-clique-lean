import Manuscript.Deletions
import Manuscript.Stationary

/-! §10.2. The evaluation σ-algebra on marked measures, jointly with the
centre and all potentials. Every measurable event factors through countably
many evaluations. The family of all evaluations separates Radon measures. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset BLBC.Sweep.Local.Manuscript
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1500000
variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}
  {P J : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {r : ℕ × ℕ}

abbrev Canonical := Pt × Signals × (ProbeTest → ℝ)

def readAll (h : Pt) (ω : Process) : Canonical :=
  (ω.1,moved h ω.2.2,fun F => ∫ z, F.f (z.1-h,z.2) ∂counting ω)

def sampleProbes (F : ℕ → ProbeTest) (w : Canonical) : Observation :=
  (w.1,w.2.1,fun n => w.2.2 (F n))

lemma separates {μ ν : Measure Marked} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (h : ∀ F : ProbeTest, ∫ z, F.f z ∂μ = ∫ z, F.f z ∂ν) : μ = ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact h ⟨f, f.continuous, f.hasCompactSupport⟩

def zeroProbe : ProbeTest := ⟨0,continuous_const,by simp [HasCompactSupport]⟩

def subfamily (i : ℕ) (z : Observation) : Observation :=
  (z.1,z.2.1,fun n => z.2.2 (Nat.pair i n))

lemma subfamily_meas (i : ℕ) : Measurable (subfamily i) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk
    (.of_eval fun n => (measurable_pi_apply (Nat.pair i n)).comp measurable_snd.snd))

@[instance_reducible] def events : MeasurableSpace Canonical where
  MeasurableSet' s := ∃ F : ℕ → ProbeTest, ∃ t : Set Observation,
    MeasurableSet t ∧ s = sampleProbes F ⁻¹' t
  measurableSet_empty := ⟨fun _ => zeroProbe,∅,MeasurableSet.empty,rfl⟩
  measurableSet_compl := by
    rintro s ⟨F,t,ht,rfl⟩
    exact ⟨F,tᶜ,ht.compl,rfl⟩
  measurableSet_iUnion := by
    intro s hs
    choose F t ht he using hs
    let G := fun k : ℕ => F k.unpair.1 k.unpair.2
    refine ⟨G,⋃ i, subfamily i ⁻¹' t i,
      MeasurableSet.iUnion (fun i => (subfamily_meas i) (ht i)),?_⟩
    rw [preimage_iUnion]
    apply iUnion_congr
    intro i
    have e : subfamily i ∘ sampleProbes G = sampleProbes (F i) := by
      funext w
      simp [subfamily, sampleProbes, G]
    rw [he i, ← preimage_comp, e]

lemma countable_events {s : Set Canonical} (hs : MeasurableSet s) :
    ∃ F : ℕ → ProbeTest, ∃ t : Set Observation, MeasurableSet t ∧ s = sampleProbes F ⁻¹' t := by
  have h : Measurable[events, inferInstance] (id : Canonical → Canonical) := by
    let : MeasurableSpace Canonical := events
    have hsampleProbes (F : ℕ → ProbeTest) : Measurable[events, inferInstance] (sampleProbes F) :=
      fun t ht => ⟨F,t,ht,rfl⟩
    have h0 := hsampleProbes (fun _ => zeroProbe)
    refine h0.fst.prodMk (h0.snd.fst.prodMk (.of_eval fun F => ?_))
    exact (measurable_pi_apply (0 : ℕ)).comp (hsampleProbes (fun _ => F)).snd.snd
  exact h hs

lemma all_meas (hv : ∀ᵐ ω ∂(π : Measure Process), validLists ω) (h : Pt) :
    AEMeasurable (readAll h) (π : Measure Process) := by
  let g : Process → Canonical := fun ω =>
    (ω.1,moved h ω.2.2,fun F => evaluate (Manuscript.pull F h) ω)
  have hg : Measurable g :=
    measurable_fst.prodMk (((moved_cont h).measurable.comp measurable_snd.snd).prodMk
      (Measurable.of_eval fun _ => evaluate_meas _))
  apply hg.aemeasurable.congr
  filter_upwards [hv] with ω hw
  exact Prod.ext rfl (Prod.ext rfl (funext fun F => evaluate_eq _ hw))

theorem all_stationary (hv : ∀ᵐ ω ∂(π : Measure Process), validLists ω)
    (hr : ∀ (F : ℕ → ProbeTest) (h : Pt), AEMeasurable (readProcess F h) (π : Measure Process) ∧
      (π : Measure Process).map (readProcess F h) = (π : Measure Process).map (readProcess F 0))
    (h : Pt) :
    (π : Measure Process).map (readAll h) = (π : Measure Process).map (readAll 0) := by
  ext s hs
  rw [Measure.map_apply_of_aemeasurable (all_meas hv h) hs,
    Measure.map_apply_of_aemeasurable (all_meas hv 0) hs]
  obtain ⟨F,t,ht,rfl⟩ := countable_events hs
  change (π : Measure Process) (readProcess F h ⁻¹' t) =
    (π : Measure Process) (readProcess F 0 ⁻¹' t)
  rw [← Measure.map_apply_of_aemeasurable (hr F h).1 ht, (hr F h).2,
    Measure.map_apply_of_aemeasurable (hr F 0).1 ht]

end
end BLBC.Sweep.Local.Paper
