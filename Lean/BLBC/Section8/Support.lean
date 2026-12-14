import BLBC.Section8.Formula

/-!
# Strict order, two-sided support and finite velocities in the mean law
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Second

def near (ξ : Measure ℝ) (x : ℝ) :=
  (∀ a, a < x → 0 < ξ (Ioo a x)) ∧ (∀ b, x < b → 0 < ξ (Ioo x b))

def coreSet (ξ : Measure ℝ) := (toMeasurable ξ {x | ¬ near ξ x})ᶜ

def ordinary (b : CompactMark) :=
  b.2.1 ≠ ⊥ ∧ b.2.1 ≠ ⊤ ∧ b.2.2 ≠ ⊥ ∧ b.2.2 ≠ ⊤

def regular (S : Set ℝ) (b c : CompactMark) :=
  ordinary b ∧ ordinary c ∧ (b.1:ℝ) ∈ S ∧ (c.1:ℝ) ∈ S ∧ (b.1:ℝ) < c.1

def legal (S : Set ℝ) (z : View) :=
  z.2.1 ∈ unitCell ∧ regular S z.2.2.1 z.2.2.2

lemma coreSet_meas (ξ : Measure ℝ) : MeasurableSet (coreSet ξ) :=
  (measurableSet_toMeasurable _ _).compl

lemma coreSet_mem (ξ : Measure ℝ) [NullSingletonClass ξ] : ∀ᵐ x ∂ξ, x ∈ coreSet ξ := by
  apply compl_mem_ae_iff.mpr
  rw [measure_toMeasurable]
  exact ae_iff.mp (nearby ξ)

lemma near_of_core {ξ : Measure ℝ} {x : ℝ} (hx : x ∈ coreSet ξ) : near ξ x :=
  by_contra fun h => hx (subset_toMeasurable ξ {x | ¬ near ξ x} h)

lemma ordinary_meas : MeasurableSet {b | ordinary b} := by
  have h (f : CompactMark → EReal) (hf : Measurable f) (a : EReal) :
      MeasurableSet {b | f b ≠ a} :=
    (measurableSet_eq_fun hf (measurable_const (a := a))).compl
  exact (h _ measurable_snd.fst ⊥).inter ((h _ measurable_snd.fst ⊤).inter
    ((h _ measurable_snd.snd ⊥).inter (h _ measurable_snd.snd ⊤)))

lemma legal_meas {S : Set ℝ} (hs : MeasurableSet S) : MeasurableSet {z | legal S z} := by
  have hx : Measurable (fun z : View => (z.2.2.1.1:ℝ)) := by fun_prop
  have hy : Measurable (fun z : View => (z.2.2.2.1:ℝ)) := by fun_prop
  exact (cell_meas.preimage measurable_snd.fst).inter
    ((ordinary_meas.preimage measurable_snd.snd.fst).inter
    ((ordinary_meas.preimage measurable_snd.snd.snd).inter
    ((hs.preimage hx).inter
    ((hs.preimage hy).inter (measurableSet_lt hx hy)))))

lemma ordinary_compactify (b : EndMark) : ordinary (compactify b) :=
  ⟨EReal.coe_ne_bot _,EReal.coe_ne_top _,EReal.coe_ne_bot _,EReal.coe_ne_top _⟩

variable {ξ : Measure ℝ} {μ : ProbabilityMeasure Label} {Q : Set Pt} {S : Set ℝ}

lemma base_regular [IsProbabilityMeasure ξ] (hj : (μ : Measure Label).fst = ξ.prod unitVolume)
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hS : ∀ᵐ x ∂ξ, x ∈ S) (hs : MeasurableSet S) :
    ∀ᵐ d ∂(fullLimit ξ μ : Measure PairData),
      d.2.1.1 ∈ Icc (0:ℝ) 1 ∩ S ∧ d.2.2.1 ∈ Icc (0:ℝ) 1 ∩ S ∧ d.2.1.1 < d.2.2.1 := by
  have ha : ∀ᵐ e ∂(μ : Measure Label), e.1.1 ∈ Icc (0:ℝ) 1 ∩ S := by
    apply ae_of_ae_map (f := Prod.fst) (p := fun p : Pt => p.1 ∈ Icc (0:ℝ) 1 ∩ S)
      measurable_fst.aemeasurable
    change ∀ᵐ p ∂(μ : Measure Label).fst, p.1 ∈ Icc (0:ℝ) 1 ∩ S
    rw [hj]
    exact Measure.quasiMeasurePreserving_fst.ae (hξ.and hS)
  have hm : MeasurableSet (Icc (0:ℝ) 1 ∩ S) := measurableSet_Icc.inter hs
  have hx : Measurable (fun d : PairData => d.2.1.1) := by fun_prop
  have hy : Measurable (fun d : PairData => d.2.2.1) := by fun_prop
  apply (ae_map_iff limitData_meas.aemeasurable
    ((hm.preimage hx).inter ((hm.preimage hy).inter (measurableSet_lt hx hy)))).mpr
  exact (ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae ha)).and
    ((ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae ha)).and
      (ae_restrict_mem ascending_meas))

theorem target_legal [IsProbabilityMeasure ξ] (hj : (μ : Measure Label).fst = ξ.prod unitVolume)
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hS : ∀ᵐ x ∂ξ, x ∈ S) (hs : MeasurableSet S) (Q : Set Pt) :
    ∀ᵐ z ∂target Q (fullLimit ξ μ), legal S z := by
  apply Filter.Eventually.filter_mono (Measure.ae_smul_measure_le _)
  apply (ae_map_iff assemble_cont.measurable.aemeasurable (legal_meas hs)).mpr
  have hu : ∀ᵐ z ∂(uniform : Measure Pt), z ∈ unitCell := ae_restrict_mem cell_meas
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae
    (base_regular hj hξ hS hs)),Measure.quasiMeasurePreserving_snd.ae hu] with s hd hz
  refine ⟨hz,ordinary_compactify _,ordinary_compactify _,?_⟩
  simp only [assemble,compactify,unitCoord,clip_eq hd.1.1,clip_eq hd.2.1.1]
  exact ⟨hd.1.2,hd.2.1.2,hd.2.2⟩

lemma target_gap [IsProbabilityMeasure ξ] (hj : (μ : Measure Label).fst = ξ.prod unitVolume)
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (Q : Set Pt) :
    ∀ᵐ z ∂target Q (fullLimit ξ μ), 0 < gap z :=
  (target_legal hj hξ (ae_of_all ξ (fun x => Set.mem_univ x)) MeasurableSet.univ Q).mono
    fun _ h => lt_max_of_lt_left (sub_pos.mpr h.2.2.2.2.2)

lemma target_finite (hv : 0 < volume Q) (ν : FiniteMeasure PairData) :
    IsFiniteMeasure (target Q ν) := by
  constructor
  rw [target,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hv.ne').lt_top (measure_lt_top _ _)

end
end BLBC.Sweep.Local

