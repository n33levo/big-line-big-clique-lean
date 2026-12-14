import Proof.Position

/-! Page 21. Projection inequalities for the three spatial measures and
strict order of every limiting triple, including repeated atoms. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1700000


variable {ω : Process} {L : ℕ} {ξ : Measure ℝ}

lemma counting_parts (hw : validLists ω) : counting ω = Measure.sum (cellLaw ω) := by
  ext S hS
  rw [counting,Measure.sum_apply_of_countable,Measure.sum_apply_of_countable]
  apply tsum_congr
  intro h
  rw [Measure.sum_apply_of_countable,tsum_eq_sum (s := Finset.range (size ω h)),
    cellLaw,sum_apply]
  · exact sum_congr rfl fun k hk => by
      rw [contribution,ite_eq_left ((hw h k).mpr (mem_range.mp hk))]
  · intro k hk
    rw [contribution,ite_eq_right (mt (hw h k).mp (mt mem_range.mpr hk)),FunLike.coe_zero,
      Pi.zero_apply]

lemma global_bound (hw : validLists ω) (hc : CellBound ω L) (b : Bool) :
    (T (counting ω)).map (face b) ≤ (L:ℝ≥0) • P (counting ω) := by
  apply Measure.le_iff.mpr
  intro S hs
  have he (ν : Measure Marked) :
      (T ν).map (face b) S = ν ((tripleLoc ⁻¹' (face b ⁻¹' S)) ∩ hiddenSet) := by
    rw [T,Measure.map_apply (face_cont b).measurable hs,Measure.map_apply
      tripleLoc_cont.measurable ((face_cont b).measurable hs),
      Measure.restrict_apply (tripleLoc_cont.measurable ((face_cont b).measurable hs))]
  have hp (ν : Measure Marked) :
      ((L:ℝ≥0) • P ν) S = (L:ℝ≥0∞) * ν (pairLoc ⁻¹' S) := by
    rw [smul_apply,ENNReal.smul_def,smul_eq_mul,ENNReal.coe_natCast,P,
      Measure.map_apply pairLoc_cont.measurable hs]
  rw [he,hp,counting_parts hw,Measure.sum_apply_of_countable,Measure.sum_apply_of_countable,
    ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum (fun h => (he _).symm.le.trans ((hc h b S).trans (hp _).le))

def Projections (ω : Process) (L : ℕ) : Prop :=
  (M (counting ω)).map forget = P (counting ω) ∧
  (T (counting ω)).map outer = H (counting ω) ∧ H (counting ω) ≤ P (counting ω) ∧
  ∀ b, (T (counting ω)).map (face b) ≤ (L:ℝ≥0) • P (counting ω)

lemma projection_bounds (hw : validLists ω) (hc : CellBound ω L) : Projections ω L :=
  ⟨forget_M _,outer_T _,blocked_le _,global_bound hw hc⟩

lemma ordered_pairs (hξ : ∀ᵐ y ∂ξ, y ∈ Set.Icc (0:ℝ) 1) (hw : validLists ω)
    (hp : properMarks ξ ω) :
    ∀ᵐ z ∂P (counting ω), orderedEnds z.2 := by
  apply (ae_map_iff pairLoc_cont.measurable.aemeasurable
    (p := fun z : Pt × Pt => orderedEnds z.2) (orderedEnds_meas.preimage measurable_snd)).mpr
  rw [counting_parts hw,Measure.ae_sum_iff]
  intro h
  rw [ae_iff,cellLaw,sum_apply]
  apply Finset.sum_eq_zero
  intro k hk
  obtain ⟨_,_,ha,hb,he⟩ := proper_endpoints hp ((hw _ _).mpr (mem_range.mp hk))
  have hz : orderedEnds (pairLoc (atSlot ω h k)).2 :=
    ⟨(near_interior hξ ha).1,he,(near_interior hξ hb).2⟩
  simp [hz]

theorem ordered_triples (hξ : ∀ᵐ y ∂ξ, y ∈ Set.Icc (0:ℝ) 1) (hw : validLists ω)
    (hp : properMarks ξ ω) (hc : Projections ω L) :
    ∀ᵐ z ∂T (counting ω), TripleOrder z.2 := by
  have hs (b : Bool) : ∀ᵐ z ∂T (counting ω), orderedEnds (face b z).2 :=
    ae_of_ae_map (face_cont b).measurable.aemeasurable
      ((Measure.absolutelyContinuous_of_le_smul (hc.2.2.2 b)).ae_le (ordered_pairs hξ hw hp))
  filter_upwards [hs true,hs false] with z h₁ h₂
  exact ⟨h₁.1,h₁.2.1,h₂.2.1,h₂.2.2⟩

theorem every_triple (hw : validLists ω) (ht : ∀ᵐ z ∂T (counting ω), TripleOrder z.2)
    (h : Grid) (k : ℕ) (hk : k < size ω h) (hf : atSlot ω h k ∈ hiddenSet) :
    TripleOrder (tripleLoc (atSlot ω h k)).2 := by
  have he := ae_of_ae_map tripleLoc_cont.measurable.aemeasurable ht
  change ∀ᵐ z ∂(counting ω).restrict hiddenSet, TripleOrder (tripleLoc z).2 at he
  rw [ae_restrict_iff' hidden_clopen.isClosed.measurableSet,counting_parts hw,
    Measure.ae_sum_iff] at he
  have hh := he h
  have hd : Measure.dirac (atSlot ω h k) ≤ cellLaw ω h :=
    Finset.single_le_sum (f := fun i => Measure.dirac (atSlot ω h i)) (by intros; exact bot_le)
      (mem_range.mpr hk)
  have hz := (Measure.absolutelyContinuous_of_le hd).ae_le hh
  have hv : atSlot ω h k ∈ hiddenSet → TripleOrder (tripleLoc (atSlot ω h k)).2 := by
    simpa [ae_iff] using hz
  exact hv hf


end
end BLBC.Sweep.Local.AsWritten
