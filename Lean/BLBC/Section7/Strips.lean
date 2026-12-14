import BLBC.Section6.Product

/-!
# Uniform strip estimates from the diffuse product law
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
noncomputable section

def thin (a : Pt × Pt) (δ : ℝ) := square ∩ {q | |det2 a.2 (q-a.1)| ≤ δ}

lemma thin_closed (a : Pt × Pt) (δ : ℝ) : IsClosed (thin a δ) :=
  square_compact.isClosed.inter (isClosed_le (by unfold det2; fun_prop) continuous_const)

lemma line_null (ξ : Measure ℝ) [NullSingletonClass ξ] (a : Pt × Pt) (ha : ‖a.2‖ = 1) :
    ξ.prod unitVolume (thin a 0) = 0 := by
  have hne : a.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  rw [measure_eq_zero_iff_ae_notMem]
  apply (Measure.ae_prod_iff_ae_ae (thin_closed a 0).measurableSet.compl).mpr
  have hx : ∀ᵐ x ∂ξ, x ∉ ({a.1.1} : Set ℝ) := measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  filter_upwards [hx] with x h
  have hx' : x-a.1.1 ≠ 0 := sub_ne_zero.mpr h
  let y₀ := a.1.2 + a.2.2 * (x-a.1.1) / a.2.1
  have hy : ∀ᵐ y ∂unitVolume, y ∉ ({y₀} : Set ℝ) := by
    unfold unitVolume
    exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton _))
  filter_upwards [hy] with y hy' he
  have hd : det2 a.2 ((x,y)-a.1) = 0 := abs_nonpos_iff.mp he.2
  simp only [det2,Prod.fst_sub,Prod.snd_sub] at hd
  by_cases hv : a.2.1 = 0
  · rw [hv,zero_mul,zero_sub,neg_eq_zero] at hd
    exact hne (Prod.ext hv ((mul_eq_zero.mp hd).resolve_right hx'))
  apply hy'
  change y = a.1.2 + a.2.2 * (x-a.1.1) / a.2.1
  field_simp
  linarith only [hd]

lemma thin_neighborhood (μ : ProbabilityMeasure Pt) {a : Pt × Pt}
    (ha : (μ : Measure Pt) (thin a 0) = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ F, IsClosed F ∧ (μ : Measure Pt) F < ENNReal.ofReal ε ∧
      ∀ᶠ b in 𝓝 (a,(0:ℝ)), thin b.1 b.2 ⊆ F := by
  obtain ⟨U,hU,hu,hμ⟩ := (thin a 0).exists_isOpen_lt_of_lt (μ := (μ : Measure Pt)) _
    (ha.trans_lt (ENNReal.ofReal_pos.mpr he))
  have hk := square_compact.of_isClosed_subset (thin_closed a 0) inter_subset_left
  obtain ⟨V,hv,hsub,hcl⟩ := hk.exists_isOpen_closure_subset (hu.mem_nhdsSet.mpr hU)
  refine ⟨closure V,isClosed_closure,(measure_mono hcl).trans_lt hμ,?_⟩
  let W : Set (((Pt × Pt) × ℝ) × Pt) :=
    {b | b.2 ∈ V} ∪ {b | b.1.2 < |det2 b.1.1.2 (b.2-b.1.1.1)|}
  have hw : IsOpen W := (hv.preimage continuous_snd).union
    (isOpen_lt (by fun_prop) (by unfold det2; fun_prop))
  have hV : ({(a,(0:ℝ))} : Set ((Pt × Pt) × ℝ)) ×ˢ square ⊆ W := by
    rintro ⟨b,p⟩ ⟨h₁,h₂⟩
    change b = (a,(0:ℝ)) at h₁
    subst b
    change p ∈ V ∨ 0 < |det2 a.2 (p-a.1)|
    exact or_iff_not_imp_right.mpr fun hn => hsub ⟨h₂,show |det2 a.2 (p-a.1)| ≤ 0 from le_of_not_gt hn⟩
  obtain ⟨G,H,hg,_,hm,hs,hi⟩ := generalized_tube_lemma isCompact_singleton square_compact hw hV
  filter_upwards [hg.mem_nhds (singleton_subset_iff.mp hm)] with b hb p hp
  have hor : p ∈ V ∨ b.2 < |det2 b.1.2 (p-b.1.1)| := hi (show (b,p) ∈ G ×ˢ H from ⟨hb,hs hp.1⟩)
  exact subset_closure (hor.resolve_right (not_lt.mpr hp.2))

theorem uniform_strips {ξ : Measure ℝ} [NullSingletonClass ξ] {μ : ProbabilityMeasure Pt}
    (he : (μ : Measure Pt) = ξ.prod unitVolume) {μn : ℕ → ProbabilityMeasure Pt}
    (ht : Tendsto μn atTop (𝓝 μ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ p ∈ square, ∀ v : Pt, ‖v‖ = 1 →
      (μn n : Measure Pt).real (thin (p,v) δ) < ε := by
  by_contra h
  let d := fun n : ℕ => 1/(n+1:ℝ)
  have hd (n) : 0 < d n := by unfold d; positivity
  have hl : Tendsto d atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  have hbad (n : ℕ) : ∃ j ≥ n, ∃ a ∈ square ×ˢ sphere (0:Pt) 1,
      ε ≤ (μn j : Measure Pt).real (thin a (d n)) := by
    by_contra! hn
    apply h
    refine ⟨d n,hd n,?_⟩
    filter_upwards [eventually_ge_atTop n] with j hj p hp v hv
    exact hn j hj (p,v) ⟨hp,by simpa [mem_sphere] using hv⟩
  choose j hj a ha hm using hbad
  obtain ⟨u,hu,φ,hφ,hlim⟩ := (square_compact.prod (isCompact_sphere _ _)).tendsto_subseq ha
  have hz : (μ : Measure Pt) (thin u 0) = 0 := by
    rw [he]
    exact line_null _ _ (by simpa [mem_sphere] using hu.2)
  obtain ⟨F,hf,hlt,hF⟩ := thin_neighborhood μ hz hε
  have hφ' := hφ.tendsto_atTop
  have hj' : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have hsmall := eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hf).trans_lt hlt)
  obtain ⟨n,hn,hsub⟩ := (((hj'.comp hφ').eventually hsmall).and
    ((hlim.prodMk_nhds (hl.comp hφ')).eventually hF)).exists
  exact (hm (φ n)).not_gt ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp
    ((measure_mono hsub).trans_lt hn))

end
end BLBC.Sweep
