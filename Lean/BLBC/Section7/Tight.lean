import BLBC.Section7.Tail

/-!
# Lemma 7.1. Tightness of velocities and joint compactness
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set Metric Classical
open scoped ENNReal
noncomputable section

variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {w : ℕ → Pt → Pt}
  {ξ : Measure ℝ} [NullSingletonClass ξ] {ν : ProbabilityMeasure Pt} {L t Δ B : ℕ}

def TailBound (A : ℕ → Finset Pt) (w : ℕ → Pt → Pt) : Prop :=
  ∀ C : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, C * (fast (A n) (w n) K).card ≤ (A n).card

def moving (w : Pt → Pt) (p : Pt) := (p,w p)
def joint (A : Finset Pt) (w : Pt → Pt) := empirical A (moving w)

theorem tight_of_tail {E : Type} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [Nonempty E] {f : ℕ → Pt → E}
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (ht : TailBound A w)
    (h : ∀ K : ℝ, ∃ V : Set E, IsCompact V ∧
      ∀ n, ∀ p ∈ A n, ‖w n p‖ ≤ K → f n p ∈ V) :
    IsTightMeasureSet (range (fun n => (empirical (A n) (f n) : Measure E))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨C,hC⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  have hpos : 0 < C := by
    exact_mod_cast ENNReal.inv_lt_top.mp (hC.trans_le le_top)
  obtain ⟨K,_,hK⟩ := ht C
  obtain ⟨V,hV,hv⟩ := h K
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hn.eventually (eventually_gt_atTop 0)).and hK)
  have hi (n : ℕ) : ∃ U : Set E, IsCompact U ∧ (empirical (A n) (f n) : Measure E) Uᶜ ≤ ε := by
    obtain ⟨U,hU,hu⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (empirical (A n) (f n) : Measure E))) ε hε
    exact ⟨U,hU,hu _ (mem_singleton _)⟩
  choose U hU hu using hi
  let J := ⋃ i ∈ Finset.range N, U i
  have hj : IsCompact J := (Finset.range N).isCompact_biUnion fun i _ => hU i
  refine ⟨V ∪ J,hV.union hj,?_⟩
  rintro _ ⟨n,rfl⟩
  rcases lt_or_ge n N with hlt|hge
  · refine (measure_mono (compl_subset_compl.mpr ?_)).trans (hu n)
    exact fun x hx => Or.inr (mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr hlt,hx⟩)
  obtain ⟨hne,hcard⟩ := hN n hge
  refine (measure_mono (compl_subset_compl.mpr subset_union_left)).trans ?_
  rw [empirical_apply (Finset.card_pos.mp hne) hV.measurableSet.compl]
  refine (fraction_bound hne hpos ?_).trans hC.le
  apply le_trans _ hcard
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp
  obtain ⟨hp',hout⟩ := hp
  exact Finset.mem_filter.mpr ⟨hp',lt_of_not_ge fun hle => hout (hv n p hp' hle)⟩

theorem lemma_7_1 (hB : ThmBound L t Δ B) (hb : 0 < B)
    (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hw : ∀ n, IsMotion (A n) (w n) ∧ Quantile (A n) (w n) (cutoff B L (A n).card))
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hq : ∀ n, ∀ p ∈ A n, p ∈ square) (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (ht : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν)) :
    IsTightMeasureSet (range (fun n => (empirical (A n) (w n) : Measure Pt))) ∧
    IsTightMeasureSet (range (fun n => (joint (A n) (w n) : Measure (Pt × Pt)))) := by
  have htail : TailBound A w := tail_count hB hb ha hw hn hq he ht
  constructor
  · apply tight_of_tail hn htail
    exact fun K => ⟨closedBall 0 K,isCompact_closedBall _ _,fun _ _ _ h => by
      simpa [mem_closedBall] using h⟩
  · unfold joint
    apply tight_of_tail hn htail
    exact fun K => ⟨square ×ˢ closedBall 0 K,square_compact.prod (isCompact_closedBall _ _),
      fun n p hp h => ⟨hq n p hp,show w n p ∈ closedBall (0:Pt) K by simpa [mem_closedBall] using h⟩⟩

theorem joint_subsequence
    (h : IsTightMeasureSet (range (fun n => (joint (A n) (w n) : Measure (Pt × Pt))))) :
    ∃ (μ : ProbabilityMeasure (Pt × Pt)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => joint (A (φ n)) (w (φ n))) atTop (𝓝 μ) := by
  let g := fun n => joint (A n) (w n)
  have hc : IsCompact (closure (range g)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply h.subset
    rintro m ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨n,rfl⟩
  obtain ⟨μ,_,φ,hφ,ht⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self (f := g) n))
  exact ⟨μ,φ,hφ,ht⟩

end
end BLBC.Sweep
