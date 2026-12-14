import BLBC.Section6.Images

/-!
# Section 6. Projective normalization to a diffuse product law
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set Finset
noncomputable section

/-- Starting with the predecessor bound and a failure of the next bound,
obtain actual admissible nonrigid point sets of growing order in the
square with distinct abscissas and product spatial limit. -/
theorem projective_normalization {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedAdmissible L t Δ) :
    ∃ (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (w : ℕ → Pt → Pt)
      (ξ : Measure ℝ) (ν : ProbabilityMeasure Pt),
      (∀ n, Admissible L t Δ (A n) (D n)) ∧
      (∀ n, IsMotion (A n) (w n) ∧ ¬ IsProjectiveOn (A n) (w n)) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      (∀ n, ∀ p ∈ A n, p ∈ square) ∧ (∀ n, InjOn Prod.fst (A n : Set Pt)) ∧
      IsProbabilityMeasure ξ ∧ NullSingletonClass ξ ∧ (∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) ∧
      (ν : Measure Pt) = ξ.prod unitVolume ∧
      Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν) := by
  obtain ⟨A,D,w,P,x,z,y,ε,l,had,hw,hn,_,hρ,htyp,hc,hf,hne,hd,_,hs,_,ht,hr⟩ := ordered_cuts hp hu
  obtain ⟨a,b,ha,hb,hpos⟩ := inner_interval hc hne
  have hsize := (retain_size hn hc hr ht hs (Icc_subset_Ioo ha hb) hpos).2
  let Q := fun n => retain (A n) (l n) (Icc a b)
  let B := fun n => fitted (A n) (l n) x z y a b
  let g := fun n => mark (A n) (l n) x z y
  have hcompact : ∀ᶠ n in atTop, (Q n).Nonempty ∧
      ∀ p ∈ Q n, g n p ∈ Icc (0:ℝ) 1 ×ˢ square := by
    filter_upwards [hsize.eventually (eventually_gt_atTop 0),fit_square hn hc hr ha hb]
      with n hn' hh
    refine ⟨card_pos.mp hn',fun p h => ?_⟩
    have hm := (mem_band.mp h).1
    exact ⟨⟨(R_pos hm).le,R_le hm⟩,hh p h⟩
  obtain ⟨μ,φ,hφ,hμ⟩ := extract_empirical (isCompact_Icc.prod square_compact) hcompact
  have hφ' := hφ.tendsto_atTop
  have he := coordinate_product hn hc hr htyp ht hs ha hb hpos hφ' hμ
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ continuous_snd
  obtain ⟨m,hm⟩ := hp L Δ
  have hB := hm.mono (Nat.le_succ _)
  have hout := hφ'.eventually (fitted_facts hB (Nat.succ_pos _) had hw hn hc hr ha hb hsize)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hout
  let ψ := fun n => φ (n + N)
  have hψ := hφ'.comp (tendsto_add_atTop_nat N)
  have hgood (n : ℕ) : (B (ψ n)).card = (Q (ψ n)).card ∧ (∀ p ∈ B (ψ n), p ∈ square) ∧
      InjOn Prod.fst (B (ψ n) : Set Pt) ∧
      (empirical (Q (ψ n)) (g (ψ n))).map Prod.snd = empirical (B (ψ n)) id ∧
      ∃ (D' : SimpleGraph Pt) (w' : Pt → Pt), Admissible L t Δ (B (ψ n)) D' ∧
        IsMotion (B (ψ n)) w' ∧ ¬ IsProjectiveOn (B (ψ n)) w' :=
    hN _ (Nat.le_add_left N n)
  choose D' w' hf' using fun n => (hgood n).2.2.2.2
  obtain ⟨hprob,hdiff,hmem⟩ := xi_properties hc hpos hd
  refine ⟨B ∘ ψ,D',w',xi P x z y a b,μ.map Prod.snd,fun n => (hf' n).1,fun n => (hf' n).2,
    ?_,fun n => (hgood n).2.1,fun n => (hgood n).2.2.1,hprob,hdiff,hmem,he,?_⟩
  · exact (hsize.comp hψ).congr' (Eventually.of_forall fun n => (hgood n).1.symm)
  · exact (hlim.comp (tendsto_add_atTop_nat N)).congr'
      (Eventually.of_forall fun n => (hgood n).2.2.2.1)

end
end BLBC.Sweep
