import Proof.Projection

/-!
# Joint laws of the local configurations
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

/-- The extension is prescribed everywhere, including outside the zonogon. -/
def projects (P : Finset Pt) (i : Test) (g : C(Pt,ℝ)) : Prop :=
  InjOn Prod.fst (P : Set Pt) → (∀ p ∈ P, p ∈ square) → 2 ≤ P.card →
    ∀ z, g z = Second.potential P (test i) (Paper.nearest P z)

lemma extension_exists (P : Finset Pt) (i : Test) :
    ∃ g : {g : C(Pt,ℝ) // projects P i g}, LipschitzWith (bound i) g.val ∧
      (InjOn Prod.fst (P : Set Pt) → (∀ p ∈ P, p ∈ square) → 2 ≤ P.card →
        EqOn (Second.potential P (test i)) g.val (Second.polygon P)) := by
  by_cases h : InjOn Prod.fst (P : Set Pt) ∧ (∀ p ∈ P, p ∈ square) ∧ 2 ≤ P.card
  · have hl := Paper.projected_lipschitz h.1 h.2.1 h.2.2 i
    refine ⟨⟨⟨_,hl.continuous⟩, fun _ _ _ _ => rfl⟩,hl,?_⟩
    intro _ _ _ x hx
    exact congrArg (Second.potential P (test i)) (Paper.nearest_self hx).symm
  · exact ⟨⟨0,fun hx hs hn => (h ⟨hx,hs,hn⟩).elim⟩,
      by simp [lipschitzWith_iff_dist_le_mul]; intros; positivity,
      fun hx hs hn => (h ⟨hx,hs,hn⟩).elim⟩

def extension (P : Finset Pt) (i : Test) := (extension_exists P i).choose.val

lemma extension_projection (P : Finset Pt) (i : Test) : projects P i (extension P i) :=
  (extension_exists P i).choose.property

def signals (P : Finset Pt) (q : Pt) : Signals := fun i =>
  ⟨pointed P.card (extension P i) q,pointed_mem _ _ (extension_exists P i).choose_spec.1⟩

lemma signals_cont (P : Finset Pt) : Continuous (signals P) :=
  continuous_pi fun i => (pointed_cont P.card (extension P i)).subtype_mk _

def raw (P : Finset Pt) (D : SimpleGraph Pt) (w : Pt → Pt) (q : Pt) : Process :=
  (q,records P D w q,signals P q)

lemma raw_meas (P : Finset Pt) (D : SimpleGraph Pt) (w : Pt → Pt) : Measurable (raw P D w) :=
  measurable_id.prodMk ((records_meas P D w).prodMk (signals_cont P).measurable)

def law (m : ProbabilityMeasure Pt) (P : Finset Pt) (D : SimpleGraph Pt) (w : Pt → Pt) :=
  m.map (raw P D w)

lemma law_map (m : ProbabilityMeasure Pt) (P : Finset Pt) (D : SimpleGraph Pt) (w : Pt → Pt) :
    (law m P D w : Measure Process) = (m : Measure Pt).map (raw P D w) := rfl

lemma law_center (m : ProbabilityMeasure Pt) (P : Finset Pt) (D : SimpleGraph Pt) (w : Pt → Pt) :
    (law m P D w).map Prod.fst = m := by
  apply Subtype.ext
  change (law m P D w : Measure Process).map Prod.fst = (m : Measure Pt)
  rw [law_map,Measure.map_map measurable_fst (raw_meas P D w)]
  exact Measure.map_id

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}

lemma signal_formula (i : Test) {P : Finset Pt}
    (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square) (hn : 2 ≤ P.card)
    {q z : Pt} (hq : q ∈ Second.polygon P) (hz : atOffset P.card q z ∈ Second.polygon P) :
    (signals P q i).val z = (P.card:ℝ) * (Second.potential P (test i) (atOffset P.card q z)
        - Second.potential P (test i) q) := by
  have he := (extension_exists P i).choose_spec.2 hx hs hn
  rw [he hz,he hq]
  rfl

lemma law_support (hc : IsCompact Q) (hm : ∀ᵐ q ∂(m : Measure Pt), q ∈ Q) (P : Finset Pt)
    (D : SimpleGraph Pt) (w : Pt → Pt) : law m P D w (allowed Q)ᶜ = 0 := by
  rw [ProbabilityMeasure.null_iff_toMeasure_null,law_map,
    Measure.map_apply (raw_meas _ _ _) (allowed_compact hc).measurableSet.compl]
  exact measure_eq_zero_iff_ae_notMem.mpr (hm.mono fun q hq hn => hn ⟨hq,mem_univ _⟩)

theorem joint_subseq (hc : IsCompact Q) (hm : ∀ᵐ q ∂(m : Measure Pt), q ∈ Q)
    (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (v : ℕ → Pt → Pt) :
    ∃ (π : ProbabilityMeasure Process) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => law m (A (φ n)) (D (φ n)) (v (φ n))) atTop (𝓝 π) ∧
      π.map Prod.fst = m := by
  let _ := TopologicalSpace.metrizableSpaceMetric Process
  have hk := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ => 0) (K := fun _ => allowed Q) tendsto_const_nhds
    (fun _ => allowed_compact hc) (.inl inferInstance)
  obtain ⟨π,_,φ,hφ,ht⟩ := hk.tendsto_subseq (x := fun n => law m (A n) (D n) (v n))
    (fun _ _ => (law_support hc hm _ _ _).le)
  have hpr := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht continuous_fst
  simp only [Function.comp_apply,law_center] at hpr
  exact ⟨π,φ,hφ,ht,tendsto_nhds_unique hpr tendsto_const_nhds⟩

end
end BLBC.Sweep.Local
