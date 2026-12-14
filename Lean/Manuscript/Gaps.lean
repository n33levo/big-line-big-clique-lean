import Manuscript.Tightness
import BLBC.Section8.Packing

/-! §10.2. Count pairs of small horizontal gap in an arbitrary bounded
spatial window. The normalized ordered product count tends to zero as
the gap goes to zero, by (8.3) and diffuseness. -/
namespace BLBC.Sweep.Local.Manuscript
open MeasureTheory Filter Topology Set Finset Classical
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 900000
def slab (γ : ℝ) := {z : Pt × Pt | dist z.1.1 z.2.1 ≤ γ}

lemma slab_closed (γ : ℝ) : IsClosed (slab γ) :=
  isClosed_le (by fun_prop) continuous_const

lemma finite_slab (P : Finset Pt) (hn : 0 < P.card) (γ : ℝ) :
    ((empirical P id).prod (empirical P id) : Measure (Pt × Pt)).real (slab γ) =
      (((P ×ˢ P).filter fun z => dist z.1.1 z.2.1 ≤ γ).card:ℝ) / (P.card : ℝ)^2 := by
  let U := slab γ
  have hu := (slab_closed γ).measurableSet
  let g := U.indicator (fun _ => (1:ℝ))
  have hi : Integrable g ((empirical P id : Measure Pt).prod (empirical P id : Measure Pt)) := by
    rw [← ProbabilityMeasure.toMeasure_prod]
    exact (integrable_const _).indicator hu
  have e := Second.empirical_double hn id g hi
  unfold g U at e
  rw [integral_indicator hu, setIntegral_one_eq_measureReal] at e
  rw [e]
  simp only [Set.indicator,slab,id,Set.mem_ofPred_eq]
  rw [Finset.card_filter]
  push_cast
  rfl

variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {w : ℕ → Pt → Pt}
  {ξ : Measure ℝ} [NullSingletonClass ξ] {ν : ProbabilityMeasure Pt} {L t Δ B : ℕ}


lemma slab_null (he : (ν : Measure Pt) = ξ.prod unitVolume) :
    (ν.prod ν : Measure (Pt × Pt)) (slab 0) = 0 := by
  rw [ProbabilityMeasure.toMeasure_prod,measure_eq_zero_iff_ae_notMem]
  refine (Measure.ae_prod_iff_ae_ae (μ := (ν : Measure Pt)) (ν := (ν : Measure Pt))
    (p := fun z => z ∉ slab 0) (slab_closed 0).measurableSet.compl).mpr ?_
  filter_upwards with x
  have hx : ∀ᵐ y ∂(ν : Measure Pt), x.1 ≠ y.1 := by
    apply ae_of_ae_map (f := Prod.fst) (p := fun a => x.1 ≠ a) measurable_fst.aemeasurable
    change ∀ᵐ a ∂(ν : Measure Pt).fst, x.1 ≠ a
    rw [he,Measure.fst_prod]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := ξ) x.1)]
      with a h using fun e => h e.symm
  filter_upwards [hx] with y hy hi
  have h : dist x.1 y.1 ≤ 0 := hi
  exact hy (dist_le_zero.mp h)

lemma small_slab (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (ht : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν)) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop,
      ((empirical (A n) id).prod (empirical (A n) id) : Measure (Pt × Pt)).real (slab γ) < ε := by
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd : ∀ n, 0 < d n := fun _ => by unfold d; positivity
  have hl : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Antitone (fun n => slab (d n)) := by
    intro i j hij z hz
    apply le_trans (show dist z.1.1 z.2.1 ≤ d j from hz)
    unfold d
    gcongr
  have h := tendsto_measure_iInter_atTop (μ := (ν.prod ν : Measure (Pt × Pt)))
    (fun n => (slab_closed (d n)).measurableSet.nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  have ei : (⋂ n, slab (d n)) = slab 0 := by
    ext z
    rw [Set.mem_iInter]
    exact ⟨fun h' => ge_of_tendsto hl (Eventually.of_forall h'),
      fun h' n => le_trans (show dist z.1.1 z.2.1 ≤ 0 from h') (hd n).le⟩
  rw [ei, slab_null he] at h
  obtain ⟨k,hk⟩ := (h.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)).exists
  refine ⟨d k,hd k,?_⟩
  have ht' := Second.product_limit ht
  filter_upwards [eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht' (slab_closed (d k))).trans_lt hk)]
    with n hn
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hn


def closePairs (P : Finset Pt) (δ : ℝ) := (P ×ˢ P).filter (fun z => dist z.1.1 z.2.1 ≤ δ)

lemma small_fraction (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (ht : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν))
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    {C ε : ℝ≥0∞} (hc : C ≠ ∞) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ((closePairs (A n) δ).card:ℝ≥0∞) * (((A n).card:ℝ≥0∞)^2)⁻¹ * C ≤ ε := by
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (1/((k:ℝ)+1)) * C) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
        (b := C) (.inr hc)
  obtain ⟨k,hk⟩ := (hlim.eventually_lt_const hε).exists
  obtain ⟨δ,hδ,hs⟩ := small_slab he ht (by positivity : (0:ℝ) < 1/((k:ℝ)+1))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hs,hn.eventually (eventually_gt_atTop 0)] with n hs hn
  apply le_trans _ hk.le
  gcongr
  rw [finite_slab (A n) hn δ] at hs
  change ((closePairs (A n) δ).card:ℝ) / ((A n).card:ℝ)^2 < _ at hs
  have h := ENNReal.ofReal_le_ofReal hs.le
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv] at h
  exact h

end
end BLBC.Sweep.Local.Manuscript
