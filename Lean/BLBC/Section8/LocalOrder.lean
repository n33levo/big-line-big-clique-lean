import BLBC.Section8.SideLimit

/-!
# Strict order of all three abscissas and the atom exclusion criterion
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


variable {π : ProbabilityMeasure Process} {ξ : Measure ℝ} {x : ℝ}

lemma near_interior (hξ : ∀ᵐ y ∂ξ, y ∈ Set.Icc (0:ℝ) 1) (h : near ξ x) :
    0 < x ∧ x < 1 := by
  constructor
  · obtain ⟨y,hy,hy'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (h.1 (x-1) (by linarith)).ne'
      (ae_restrict_of_ae hξ)
    exact hy'.1.trans_lt hy.2
  · obtain ⟨y,hy,hy'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (h.2 (x+1) (by linarith)).ne'
      (ae_restrict_of_ae hξ)
    exact hy.1.trans_le hy'.2

lemma component_support {S : Set Details} (hs : MeasurableSet S)
    (ha : ∀ᵐ ω ∂(π : Measure Process), ∀ k < size ω 0, detail ω k ∈ S) :
    ∀ᵐ ω ∂(π : Measure Process), ∀ᵐ z ∂component π ω, z ∈ S := by
  apply Measure.ae_ae_of_ae_bind (component_meas π).aemeasurable
  rw [component_total,ae_iff]
  change ((π : Measure Process).bind listMeasure) Sᶜ = 0
  rw [Measure.bind_apply hs.compl listMeasure_meas.aemeasurable]
  apply (lintegral_eq_zero_iff (show Measurable (fun a => listMeasure a Sᶜ) from
    (Measure.measurable_coe hs.compl).comp listMeasure_meas)).mpr
  filter_upwards [ha] with ω h
  change listMeasure ω Sᶜ = 0
  rw [listMeasure,sum_apply]
  exact Finset.sum_eq_zero fun k hk => by simp [h k (Finset.mem_range.mp hk)]

def orderedEnds (p : Pt) : Prop := 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1

lemma orderedEnds_meas : MeasurableSet {p | orderedEnds p} :=
  (measurableSet_lt (measurable_const (a := (0:ℝ))) (measurable_fst (β := ℝ))).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_const (a := (1:ℝ)))))

theorem pairCount_order (hξ : ∀ᵐ y ∂ξ, y ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ properMarks ξ ω) :
    ∀ᵐ ω ∂(π : Measure Process), ∀ᵐ p ∂pairCount (component π ω), orderedEnds p := by
  have h := component_support (π := π) (orderedEnds_meas.preimage pairAbscissas_cont.measurable)
  have ha : ∀ᵐ ω ∂(π : Measure Process), ∀ k < size ω 0, orderedEnds (pairAbscissas (detail ω k)) := by
    filter_upwards [hw] with ω hω k hk
    obtain ⟨_,_,ha,hb,he⟩ := proper_endpoints hω.2 ((hω.1 0 k).mpr hk)
    exact ⟨(near_interior hξ ha).1,he,(near_interior hξ hb).2⟩
  exact (h ha).mono fun _ hh =>
    (ae_map_iff pairAbscissas_cont.measurable.aemeasurable orderedEnds_meas).mpr hh

variable {ν : Measure Details} [IsFiniteMeasure ν] {L B : ℕ}

omit [IsFiniteMeasure ν] in
lemma tripleCount_order (hp : ∀ᵐ p ∂pairCount ν, orderedEnds p)
    (hs : ∀ b, (tripleCount ν).map (branch b) ≤ (L:ℝ≥0) • pairCount ν) :
    ∀ᵐ t ∂tripleCount ν, TripleOrder t := by
  have hl := lift_null left_meas (show (tripleCount ν).map leftRanks ≤
    (L:ℝ≥0) • pairCount ν from hs true) hp
  have hr := lift_null right_meas (show (tripleCount ν).map rightRanks ≤
    (L:ℝ≥0) • pairCount ν from hs false) hp
  filter_upwards [hl,hr] with t h₁ h₂
  exact ⟨h₁.1,h₁.2.1,h₂.2.1,h₂.2.2⟩

theorem local_atom_exclusion (hp : ∀ᵐ p ∂pairCount ν, orderedEnds p)
    (hh : pairCount ν ≤ (B:ℝ≥0) • hiddenCount ν)
    (hs : ∀ b, (tripleCount ν).map (branch b) ≤ (L:ℝ≥0) • pairCount ν)
    (hr : Rectangles (pairCount ν)) :
    NullSingletonClass (pairCount ν).fst ∧ NullSingletonClass (pairCount ν).snd ∧
    NullSingletonClass (rankDerivative (pairCount ν)).variation ∧
    NoAtoms (rankDerivative (pairCount ν)).variation := by
  rw [← triple_outer] at hh
  exact atom_exclusion hr.planar (hp.mono fun _ h => h.2.1) (tripleCount_order hp hs)
    hh (hs true) (hs false)

end
end BLBC.Sweep.Local

