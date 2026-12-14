import Proof.Measures

/-! Lemma 10.1. The two adjacent pairs of a blocked pair have exactly
its position. Count preimages in each cell and keep the position when
passing to the limit. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1700000


open BoundedContinuousFunction

def cellLaw (ω : Process) (h : Grid) : Measure Marked :=
  ∑ k ∈ Finset.range (size ω h), Measure.dirac (atSlot ω h k)
instance (ω : Process) (h : Grid) : IsFiniteMeasure (cellLaw ω h) := by
  unfold cellLaw
  infer_instance

def cellSum (h : Grid) (F : Marked → ℝ) (ω : Process) :=
  ∑ k ∈ Finset.range (size ω h), F (atSlot ω h k)

lemma integral_cells (ω : Process) (h : Grid) (F : Marked → ℝ) :
    (∫ z, F z ∂cellLaw ω h) = cellSum h F ω := by
  rw [cellLaw,integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp [cellSum]

lemma cells_cont {ω : Process} (hw : validLists ω) (h : Grid) {F : Marked → ℝ}
    (hf : Continuous F) : ContinuousAt (cellSum h F) ω := by
  have hv : ∃ k, ω ∉ occupied h k := ⟨_,mt (hw h _).mp (lt_irrefl _)⟩
  have hs := (stops_open h _).eventually_mem ((stops_iff ω h _).mpr ⟨hv,rfl⟩)
  apply (continuous_finsetSum (Finset.range (size ω h))
    (fun k _ => hf.comp (atSlot_cont h k))).continuousAt.congr
  filter_upwards [hs] with y hy
  rw [cellSum,((stops_iff _ _ _).mp hy).2]
  rfl

def adjacent (b : Bool) (f : Pt × Pt → ℝ) : Marked → ℝ :=
  hiddenSet.indicator (f ∘ face b ∘ tripleLoc)

lemma adjacent_cont (b : Bool) {f : Pt × Pt → ℝ} (hf : Continuous f) :
    Continuous (adjacent b f) :=
  hidden_clopen.continuous_indicator (hf.comp ((face_cont b).comp tripleLoc_cont))

lemma adjacent_at (S : Finset Pt) (D : SimpleGraph Pt) (v : Pt → Pt) (q : Pt)
    (b : Bool) (f : Pt × Pt → ℝ) (l : Index) :
    adjacent b f (physical S D v q l) =
      if l ∈ hidden S then (f ∘ pairLoc) (physical S D v q (side S b l)) else 0 := by
  by_cases he : l ∈ hidden S
  · have e : physical S D v q l ∈ hiddenSet := by
      simp [hiddenSet,markedHidden,flags,physical,he]
    rw [adjacent,indicator_of_mem e,ite_eq_left he]
    apply congrArg f
    exact Prod.ext (side_site b he q).symm (by
      cases b <;> simp [face,tripleLoc,pairLoc,tripleAbscissas,branch,leftRanks,
        rightRanks,physical,side,pairAbscissas,xy,ends,pack])
  · simp [adjacent,hiddenSet,markedHidden,flags,Set.indicator,physical,he]

variable {S : Finset Pt} {ω : Process} {L : ℕ} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {q : ℕ → Pt}

lemma adjacent_finite (hs : ∀ x ∈ S, x ∈ square) (hL : LineBound S L)
    (D : SimpleGraph Pt) (v : Pt → Pt) (q : Pt) (h : Grid) (b : Bool)
    (f : Pt × Pt → ℝ) (hf : ∀ x, 0 ≤ f x) :
    cellSum h (adjacent b f) (raw S D v q) ≤
      (L:ℝ) * cellSum h (f ∘ pairLoc) (raw S D v q) := by
  unfold cellSum
  rw [cell_sum hs,cell_sum hs]
  simp_rw [adjacent_at]
  let U := cluster S h q ∩ hidden S
  have he : (cluster S h q).filter (fun l => l ∈ hidden S) = U := by ext; simp [U]
  rw [← Finset.sum_filter,he]
  let F := fun j => (f ∘ pairLoc) (physical S D v q j)
  rw [← sum_fiberwise_of_maps_to' (s := U) (t := cluster S h q) (g := side S b)
    (fun _ e => side_cluster b e) F,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : (U.filter fun p => side S b p = j).card ≤ L :=
    le_trans (card_le_card (filter_subset_filter _ (Finset.inter_subset_right))) (side_card hL b j)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (hf _)

def CellBound (ω : Process) (L : ℕ) :=
  ∀ h b, (T (cellLaw ω h)).map (face b) ≤ (L:ℝ≥0) • P (cellLaw ω h)

lemma bound_iff (ω : Process) (h : Grid) (b : Bool) :
    (T (cellLaw ω h)).map (face b) ≤ (L:ℝ≥0) • P (cellLaw ω h) ↔
    ∀ f : (Pt × Pt) →ᵇ ℝ, (∀ x, 0 ≤ f x) →
      cellSum h (adjacent b f) ω ≤ (L:ℝ) * cellSum h (f ∘ pairLoc) ω := by
  let ν := cellLaw ω h
  let α := (T ν).map (face b)
  let β := (L:ℝ≥0) • P ν
  have : IsFiniteMeasure α := by unfold α T ν; infer_instance
  have : IsFiniteMeasure β := by unfold β P ν; infer_instance
  have e (f : (Pt × Pt) →ᵇ ℝ) : ((∫ z, f z ∂α) ≤ ∫ z, f z ∂β) ↔
      cellSum h (adjacent b f) ω ≤ (L:ℝ) * cellSum h (f ∘ pairLoc) ω := by
    unfold α β T P ν
    rw [integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,NNReal.coe_natCast,
      Measure.map_map (face_cont b).measurable tripleLoc_cont.measurable,
      integral_map ((face_cont b).comp tripleLoc_cont).measurable.aemeasurable
        f.continuous.aestronglyMeasurable,integral_map pairLoc_cont.measurable.aemeasurable
        f.continuous.aestronglyMeasurable,← integral_indicator hidden_clopen.isClosed.measurableSet,
      integral_cells,integral_cells]
    rfl
  constructor
  · intro he f hf
    exact (e f).mp (integral_mono_measure he (ae_of_all _ hf) (f.integrable β))
  · intro ht
    exact measure_le_tests (μ := α) (ν := β) fun f hf _ => (e f).mpr (ht f hf)

theorem cell_bound (hs : ∀ n, ∀ x ∈ A n, x ∈ square) (hl : ∀ n, LineBound (A n) L)
    (hw : validLists ω) (ht : Tendsto (fun n => raw (A n) (D n) (v n) (q n)) atTop (𝓝 ω)) :
    CellBound ω L := by
  intro h b
  apply (bound_iff ω h b).mpr
  intro f hf
  exact le_of_tendsto_of_tendsto
    ((cells_cont hw h (adjacent_cont b f.continuous)).tendsto.comp ht)
    (((cells_cont hw h (f.continuous.comp pairLoc_cont)).tendsto.comp ht).const_mul (L:ℝ))
    (.of_forall fun n => adjacent_finite (hs n) (hl n) (D n) (v n) (q n) h b f hf)


end
end BLBC.Sweep.Local.AsWritten
