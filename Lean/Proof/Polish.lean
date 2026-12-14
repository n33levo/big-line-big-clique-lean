import Proof.RadonPolish
import Proof.Position
import Proof.Tight
import Mathlib.Topology.MetricSpace.Polish

namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1700000


/-! The finite-cell realization is a Polish space. Each of its states
represents a locally finite counting measure, with no infinite cells. -/

def initialSegments : Set Process := {ω | ∀ h i j, i ≤ j → ω ∈ occupied h j → ω ∈ occupied h i}

lemma occupied_closed (h : Grid) (k : ℕ) : IsClosed (occupied h k) :=
  (isClosed_discrete ({true} : Set Bool)).preimage (slot_cont h k).fst

lemma closed_initial : IsClosed initialSegments := by
  have he : initialSegments = ⋂ h, ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), (occupied h j)ᶜ ∪ occupied h i := by
    ext ω
    simp only [initialSegments,mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff,imp_iff_not_or]
  rw [he]
  exact isClosed_iInter fun h => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => (occupied_open h j).isClosed_compl.union (occupied_closed h i)

lemma valid_equiv (ω : Process) : validLists ω ↔ finiteLists ω ∧ ω ∈ initialSegments := by
  constructor
  · intro hw
    refine ⟨fun h => ⟨_,mt (hw h _).mp (lt_irrefl _)⟩,fun h i j hij hj => ?_⟩
    exact (hw h i).mpr (hij.trans_lt ((hw h j).mp hj))
  rintro ⟨hf,hi⟩ h k
  have he := hf h
  rw [size,dite_eq_left he]
  exact ⟨fun hk => lt_of_not_ge fun e => Nat.find_spec he (hi h _ _ e hk),
    fun hk => not_not.mp (Nat.find_min he hk)⟩

abbrev Live := {ω : Process // validLists ω}

lemma valid_gdelta : IsGδ {ω : Process | validLists ω} := by
  have he : {ω : Process | validLists ω} =
      (⋂ h, ⋃ k, (occupied h k)ᶜ) ∩ initialSegments := by
    ext ω
    simp only [mem_ofPred_eq,valid_equiv,mem_inter_iff,mem_iInter,mem_iUnion,mem_compl_iff,finiteLists]
  rw [he]
  exact (IsGδ.iInter_of_isOpen fun h => isOpen_iUnion fun k =>
    (occupied_closed h k).isOpen_compl).inter closed_initial.isGδ

theorem live_polish : PolishSpace Live := by
  let _ := TopologicalSpace.metrizableSpaceMetric (Records × Signals)
  let _ : PolishSpace (Records × Signals) := by infer_instance
  let _ : PolishSpace Process := by infer_instance
  exact valid_gdelta.polishSpace

lemma live_continuous {F : Marked → ℝ} (hc : Continuous F) (hk : HasCompactSupport F) :
    Continuous (fun ω : Live => ∫ z, F z ∂counting ω.val) := by
  obtain ⟨R,hR⟩ := spatial_bound hk
  have he : (fun ω : Live => ∫ z, F z ∂counting ω.val) =
      fun ω : Live => ∑ h ∈ box R, cellSum h F ω.val :=
    funext fun ω => integral_box ω.property hc hk hR
  rw [he]
  apply continuous_finsetSum
  intro h _
  exact continuous_iff_continuousAt.mpr fun ω =>
    (cells_cont ω.property h hc).comp continuous_subtype_val.continuousAt

variable {m : ProbabilityMeasure Pt} {Q : Set Pt}
def liveLaw (m : ProbabilityMeasure Pt) (A : Finset Pt) (D : SimpleGraph Pt) (v : Pt → Pt) :=
  m.map (fun q => (⟨raw A D v q,valid_raw A D v q⟩ : Live))

lemma live_push (m : ProbabilityMeasure Pt) (A : Finset Pt) (D : SimpleGraph Pt) (v : Pt → Pt) :
    (liveLaw m A D v).map Subtype.val = law m A D v := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [liveLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_subtype_coe ((raw_meas A D v).subtype_mk),law_map]
  rfl

lemma live_compact (hc : IsCompact Q) (N : Grid → ℕ) :
    IsCompact ((Subtype.val : Live → Process) ⁻¹' boundedCounts Q N) := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : (Subtype.val : Live → Process) '' (Subtype.val ⁻¹' boundedCounts Q N) =
      boundedCounts Q N ∩ initialSegments := by
    ext ω
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,((valid_equiv x.val).mp x.property).2⟩
    rintro ⟨hw,hi⟩
    exact ⟨⟨ω,(valid_equiv ω).mpr ⟨finite_counts Q N hw,hi⟩⟩,hw,rfl⟩
  rw [he]
  exact (counts_compact hc _).inter_right closed_initial

set_option maxHeartbeats 380000 in
theorem live_vague {ω : Process} {u : ℕ → Process} (ht : Tendsto u atTop (𝓝 ω))
    (hu : ∀ n, validLists (u n)) (hw : validLists ω) :
    Vague (fun n => counting (u n)) (counting ω) := by
  intro F hF hK
  let y : ℕ → Live := fun n => ⟨u n,hu n⟩
  have he : Tendsto y atTop (𝓝 (⟨ω,hw⟩ : Live)) := by
    rw [tendsto_subtype_rng]
    exact ht
  have hi := ((live_continuous hF hK).tendsto (⟨ω,hw⟩ : Live)).comp he
  exact hi

/-! Extract the joint limit on the closed graph so the auxiliary
records determine the same limiting measure. -/

abbrev Measures := Radons.Space Marked

def observation (ω : Live) : Measures := ⟨counting ω.val,counting_locally_finite ω.property⟩

lemma observation_continuous : Continuous observation := by
  refine continuous_iff_continuousAt.mpr fun ω => ?_
  rw [ContinuousAt, Radons.tendsto_iff]
  exact fun F hf hk => (live_continuous hf hk).tendsto ω

def consistent : Set (Measures × Live) := {p | p.1 = observation p.2}
abbrev State := ↥consistent

lemma consistent_closed : IsClosed consistent := by
  let _ : PolishSpace Measures := Radons.vague_polish
  exact isClosed_eq continuous_fst (observation_continuous.comp continuous_snd)

lemma state_polish : PolishSpace State := by
  let _ : PolishSpace Measures := Radons.vague_polish
  let _ : PolishSpace Live := live_polish
  exact consistent_closed.polishSpace

instance measures_polish : PolishSpace Measures := Radons.vague_polish
instance : MeasurableSpace Measures := borel _
instance : BorelSpace Measures := ⟨rfl⟩

def attach (ω : Live) : State := ⟨(observation ω,ω),rfl⟩
def recordsOf (ω : State) : Process := ω.val.2.val

lemma attach_continuous : Continuous attach :=
  (observation_continuous.prodMk continuous_id).subtype_mk _
lemma records_continuous : Continuous recordsOf :=
  continuous_subtype_val.comp continuous_subtype_val.snd


def stateLaw (m : ProbabilityMeasure Pt) (A : Finset Pt) (D : SimpleGraph Pt) (v : Pt → Pt) :=
  (liveLaw m A D v).map attach

lemma state_push (m : ProbabilityMeasure Pt) (A : Finset Pt) (D : SimpleGraph Pt) (v : Pt → Pt) :
    (stateLaw m A D v).map recordsOf = law m A D v := by
  rw [← live_push]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [stateLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_map records_continuous.measurable attach_continuous.measurable]
  rfl

lemma state_counts (N : Grid → ℕ) :
    IsCompact (closure (observation '' ((Subtype.val : Live → Process) ⁻¹' boundedCounts Q N))) := by
  apply Radons.relative_compact
  intro K hK
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  refine ⟨(∑ h ∈ box R, (N h:ℝ)),?_⟩
  rintro _ ⟨ω,hω,rfl⟩
  have h : ω.val ∈ boundedCounts Q N := hω
  have hsize (g : Grid) : size ω.val g ≤ N g := by
    have he : ω.val ∉ occupied g (N g) := mem_iInter.mp h.2 g
    exact le_of_not_gt fun e => he ((ω.property g _).mpr e)
  have hb : counting ω.val K ≤ ∑ g ∈ box R, (N g : ℝ≥0∞) := by
    rw [count_on ω.property R (show K ⊆ spatial R from hR)]
    refine sum_le_sum fun g _ => ?_
    calc
      _ ≤ ∑ _k ∈ Finset.range (size ω.val g), (1 : ℝ≥0∞) :=
        sum_le_sum fun k _ => prob_le_one
      _ = (size ω.val g : ℝ≥0∞) := by simp
      _ ≤ _ := by exact_mod_cast hsize g
  have he := ENNReal.toReal_mono (by simp) hb
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.natCast_ne_top _)] at he
  simpa [observation,Measure.real] using he

lemma state_compact (hc : IsCompact Q) (N : Grid → ℕ) :
    IsCompact (recordsOf ⁻¹' boundedCounts Q N) := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  let S := (Subtype.val : Live → Process) ⁻¹' boundedCounts Q N
  have he : Subtype.val '' (recordsOf ⁻¹' boundedCounts Q N) =
      (closure (observation '' S) ×ˢ S) ∩ consistent := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hh : x.val.1 = observation x.val.2 := x.property
      exact ⟨⟨subset_closure ⟨x.val.2,hx,hh.symm⟩,hx⟩,x.property⟩
    rintro ⟨⟨_,hp⟩,h⟩
    exact ⟨⟨p,h⟩,hp,rfl⟩
  rw [he]
  exact ((state_counts _).prod (live_compact hc _)).inter_right consistent_closed

theorem joint_prokhorov (hm : (m : Measure Pt) = centers Q) (hc : IsCompact Q)
    (hq : ∀ᵐ q ∂(m : Measure Pt), q ∈ Q) (hv : 0 < volume Q)
    (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (v : ℕ → Pt → Pt) :
    ∃ (π : ProbabilityMeasure Process) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => law m (A (φ n)) (D (φ n)) (v (φ n))) atTop (𝓝 π) ∧
      π.map Prod.fst = m ∧ ∀ᵐ ω ∂(π : Measure Process), validLists ω := by
  let _ : PolishSpace State := state_polish
  let _ := TopologicalSpace.metrizableSpaceMetric State
  let u := fun n : ℕ => 1 / ((n:ℝ≥0)+1)
  have hu : Tendsto u atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa [u] using (show Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) from
      tendsto_one_div_add_atTop_nhds_zero_nat)
  choose N hN using fun i => compact_counts hm hc hq hv (show 0 < u i by unfold u; positivity)
  have hk := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (K := fun i => recordsOf ⁻¹' boundedCounts Q (N i))
    hu (fun _ => state_compact hc _) (.inl inferInstance)
  have hb (n i : ℕ) : stateLaw m (A n) (D n) (v n)
      (recordsOf ⁻¹' boundedCounts Q (N i))ᶜ ≤ u i := by
    have h := hN i (A n) (D n) (v n)
    rw [← state_push,ProbabilityMeasure.map_apply _ records_continuous.measurable.aemeasurable
      (counts_compact hc _).measurableSet.compl] at h
    exact h
  obtain ⟨π,_,φ,hφ,ht⟩ := hk.tendsto_subseq (x := fun n => stateLaw m (A n) (D n) (v n)) hb
  have ht' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht records_continuous
  simp only [Function.comp_apply,state_push] at ht'
  have hpr := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht' continuous_fst
  simp only [law_center] at hpr
  refine ⟨π.map recordsOf,φ,hφ,ht',tendsto_nhds_unique hpr tendsto_const_nhds,?_⟩
  rw [ProbabilityMeasure.toMeasure_map]
  exact ae_map_iff records_continuous.measurable.aemeasurable valid_gdelta.measurableSet |>.mpr
    (ae_of_all _ fun ω => ω.val.2.property)


end
end BLBC.Sweep.Local.AsWritten
