import Manuscript.BlockerPairs
import Submission.Route

/-! Limit in (8.2) by weak convergence on the product plane. -/
namespace BLBC.Sweep.Manuscript
open MeasureTheory Filter Topology Set Finset Classical
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 900000
variable {L Δ t : ℕ}


def tube (γ : ℝ) := {z : Pt × Pt | dist z.1 z.2 ≤ γ}

lemma tube_closed (γ : ℝ) : IsClosed (tube γ) :=
  isClosed_le (by fun_prop) continuous_const

lemma finite_tube (P : Finset Pt) (hn : 0 < P.card) (γ : ℝ) :
    ((empirical P id).prod (empirical P id) : Measure (Pt × Pt)).real (tube γ) =
      (((P ×ˢ P).filter fun z => dist z.1 z.2 ≤ γ).card:ℝ) / (P.card : ℝ)^2 := by
  let U := tube γ
  have hu := (tube_closed γ).measurableSet
  let g := U.indicator (fun _ => (1:ℝ))
  have hi : Integrable g ((empirical P id : Measure Pt).prod (empirical P id : Measure Pt)) := by
    rw [← ProbabilityMeasure.toMeasure_prod]
    exact (integrable_const _).indicator hu
  have e := Second.empirical_double hn id g hi
  unfold g U at e
  rw [integral_indicator hu, setIntegral_one_eq_measureReal] at e
  rw [e]
  simp only [Set.indicator,tube,id,Set.mem_ofPred_eq]
  rw [Finset.card_filter]
  push_cast
  rfl

variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {w : ℕ → Pt → Pt}
  {ξ : Measure ℝ} [NullSingletonClass ξ] {ν : ProbabilityMeasure Pt} {L t Δ B : ℕ}


lemma tube_null (he : (ν : Measure Pt) = ξ.prod unitVolume) :
    (ν.prod ν : Measure (Pt × Pt)) (tube 0) = 0 := by
  rw [ProbabilityMeasure.toMeasure_prod,measure_eq_zero_iff_ae_notMem]
  refine (Measure.ae_prod_iff_ae_ae (μ := (ν : Measure Pt)) (ν := (ν : Measure Pt))
    (p := fun z => z ∉ tube 0) (tube_closed 0).measurableSet.compl).mpr ?_
  filter_upwards with x
  have hx : ∀ᵐ y ∂(ν : Measure Pt), x.1 ≠ y.1 := by
    apply ae_of_ae_map (f := Prod.fst) (p := fun a => x.1 ≠ a) measurable_fst.aemeasurable
    change ∀ᵐ a ∂(ν : Measure Pt).fst, x.1 ≠ a
    rw [he,Measure.fst_prod]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := ξ) x.1)]
      with a h using fun e => h e.symm
  filter_upwards [hx] with y hy hi
  have h : dist x y ≤ 0 := hi
  exact hy (congrArg Prod.fst (dist_le_zero.mp h))

lemma small_tube (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (ht : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν)) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop,
      ((empirical (A n) id).prod (empirical (A n) id) : Measure (Pt × Pt)).real (tube γ) < ε := by
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd : ∀ n, 0 < d n := fun _ => by unfold d; positivity
  have hl : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Antitone (fun n => tube (d n)) := by
    intro i j hij z hz
    apply le_trans (show dist z.1 z.2 ≤ d j from hz)
    unfold d
    gcongr
  have h := tendsto_measure_iInter_atTop (μ := (ν.prod ν : Measure (Pt × Pt)))
    (fun n => (tube_closed (d n)).measurableSet.nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  have ei : (⋂ n, tube (d n)) = tube 0 := by
    ext z
    rw [Set.mem_iInter]
    exact ⟨fun h' => ge_of_tendsto hl (Eventually.of_forall h'),
      fun h' n => le_trans (show dist z.1 z.2 ≤ 0 from h') (hd n).le⟩
  rw [ei, tube_null he] at h
  obtain ⟨k,hk⟩ := (h.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)).exists
  refine ⟨d k,hd k,?_⟩
  have ht' := Second.product_limit ht
  filter_upwards [eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht' (tube_closed (d k))).trans_lt hk)]
    with n hn
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hn


end
end BLBC.Sweep.Manuscript
