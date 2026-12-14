import BLBC.Section6.RankProduct

/-!
# The product law for the true normalized coordinates
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set
noncomputable section

def xi (P : Measure Pt) (x z y a b : ℝ) :=
  (rankLaw (diagonalLaw P x z y) (Icc a b)).map (horizontal P x z y)

variable {P : Measure Pt} {x z y a b : ℝ}

lemma xi_properties (hc : ColumnRanks P x z y)
    (hpos : 0 < diagonalLaw P x z y (Icc a b))
    (hd : NullSingletonClass ((diagonalLaw P x z y).map (horizontal P x z y))) :
    IsProbabilityMeasure (xi P x z y a b) ∧ NullSingletonClass (xi P x z y a b) ∧
      ∀ᵐ v ∂xi P x z y a b, v ∈ Icc (0:ℝ) 1 := by
  have hf := hc.finite_diagonal
  have hp := rankLaw_prob hpos
  have hm := horizontal_meas P x z y
  have hac := rankLaw_ac (diagonalLaw P x z y) (Icc a b)
  refine ⟨⟨?_⟩,⟨fun r => (hac.map hm) (measure_singleton r)⟩,?_⟩
  · rw [xi,Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]
  · apply (ae_map_iff hm.aemeasurable measurableSet_Icc).mpr
    exact hac.ae_le ((diagonal_dom _ _ _ _).ae_le ((ae_restrict_iff' measurableSet_Ioo).mpr
      (hc.cone.mono fun _ h hr => (h hr).2)))

lemma rank_projection {μ : Measure (ℝ × Pt)} {ν : Measure ℝ}
    (h : μ.map rankHeight = ν.prod unitVolume) : μ.map Prod.fst = ν := by
  have he := congrArg (fun m : Measure Pt => m.fst) h
  change (μ.map rankHeight).map Prod.fst = (ν.prod unitVolume).fst at he
  rw [Measure.map_map measurable_fst rankHeight_cont.measurable,Measure.fst_prod] at he
  exact he

lemma on_graph_product {μ : Measure (ℝ × Pt)} {ν : Measure ℝ} {g : ℝ → ℝ}
    (hg : Measurable g) (h : μ.map rankHeight = ν.prod unitVolume)
    (he : ∀ᵐ m ∂μ, m.2.1 = g m.1) :
    μ.map Prod.snd = (ν.map g).prod unitVolume := by
  have hmap : Prod.snd =ᵐ[μ] (Prod.map g (id : ℝ → ℝ)) ∘ rankHeight :=
    he.mono fun _ hm => Prod.ext hm rfl
  rw [Measure.map_congr hmap,← Measure.map_map (hg.prodMap measurable_id) rankHeight_cont.measurable,
    h,← Measure.map_prod_map _ _ hg measurable_id,Measure.map_id]

variable {A : ℕ → Finset Pt} {l : CutFamily} {φ : ℕ → ℕ} {μ : ProbabilityMeasure (ℝ × Pt)}

theorem joint_graph (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hc : ColumnRanks P x z y) (hr : Respects A l P x z y) (htyp : ∀ᵐ r ∂rho P, Typical P r)
    (hs : Tendsto (fun n => (retain (A n) (l n) (Icc a b)).card) atTop atTop)
    (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => markedLaw (A (φ n)) (l (φ n)) x z y a b) atTop (𝓝 μ))
    (hrank : (μ : Measure (ℝ × Pt)).map Prod.fst = rankLaw (diagonalLaw P x z y) (Icc a b)) :
    ∀ᵐ m ∂(μ : Measure (ℝ × Pt)), m.2.1 = horizontal P x z y m.1 := by
  have hne : ∀ᶠ n in atTop, (retain (A (φ n)) (l (φ n)) (Icc a b)).Nonempty :=
    ((hs.comp hφ).eventually (eventually_gt_atTop 0)).mono fun _ h => Finset.card_pos.mp h
  have htyp' : ∀ᵐ r ∂(rho P).restrict (Ioo x y), Typical P r :=
    Measure.restrict_le_self.absolutelyContinuous.ae_le htyp
  have hgood : ∀ᵐ r ∂(μ : Measure (ℝ × Pt)).map Prod.fst,
      r ∈ Ioo x y ∧ Typical P r ∧ 0 < gain P x z y r := by
    rw [hrank]
    exact (rankLaw_ac _ _).ae_le ((diagonal_dom _ _ _ _).ae_le
      ((ae_restrict_mem measurableSet_Ioo).and (htyp'.and hc.gain_pos)))
  unfold markedLaw at hμ
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hgood,Measure.support_mem_ae]
    with m hm hmem
  obtain ⟨j,p,hj,hp,hlim⟩ := support_sequence hμ hne hmem
  have hlabels : ∀ᶠ n in atTop, p n ∈ A ((φ ∘ j) n) :=
    Eventually.of_forall fun n => (mem_band.mp (hp n)).1
  have h := recover_horizontal hn hc hr hm.1 hm.2.1 hm.2.2 (hφ.comp hj) hlabels hlim.fst_nhds
  exact tendsto_nhds_unique hlim.snd_nhds.fst_nhds h

theorem coordinate_product [NullSingletonClass (rho P)] {ε : ℕ → ℝ}
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hc : ColumnRanks P x z y) (hr : Respects A l P x z y) (htyp : ∀ᵐ r ∂rho P, Typical P r)
    (ht : CutLimits A l ε P x z y) (hs : Tendsto (fun j => (A j).card * ε j) atTop atTop)
    (ha : x < a) (hb : b < y) (hpos : 0 < diagonalLaw P x z y (Icc a b))
    (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => markedLaw (A (φ n)) (l (φ n)) x z y a b) atTop (𝓝 μ)) :
    (μ : Measure (ℝ × Pt)).map Prod.snd = (xi P x z y a b).prod unitVolume := by
  have he := rank_product hn hc hr ht hs ha hb hpos hφ hμ
  have hsize := (retain_size hn hc hr ht hs (Icc_subset_Ioo ha hb) hpos).2
  exact on_graph_product (horizontal_meas _ _ _ _) he
    (joint_graph hn hc hr htyp hsize hφ hμ (rank_projection he))

end
end BLBC.Sweep
