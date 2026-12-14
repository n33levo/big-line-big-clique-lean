import Manuscript.Matching

/-! Joint laws with prescribed marginals and summably small errors. -/
namespace BLBC.Manuscript.Coupling
open MeasureTheory ProbabilityTheory Filter Topology Set Metric Classical
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 2600
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ ν : ProbabilityMeasure X} {μn : ℕ → ProbabilityMeasure X}
  {ε : ℝ} {c : ℝ≥0∞} {S : Set X}

omit [BorelSpace X] in
lemma join (h : Matched μ ν ε c S) (hs : ∀ᵐ x ∂(μ : Measure X), x ∈ S) :
    ∃ γ : Measure (X × X), γ.fst = μ ∧ γ.snd = ν ∧ γ (far X ε) ≤ 1-c := by
  obtain ⟨α,ha,hb,hf⟩ := h
  rw [Measure.restrict_eq_self_of_ae_mem hs] at ha
  have hle := hb.trans Measure.restrict_le_self
  have hm : α.snd univ = c := by
    rw [Measure.snd_univ,← Measure.fst_univ,ha,smul_apply,smul_eq_mul,measure_univ,mul_one]
  let R := (ν : Measure X) - α.snd
  let : IsFiniteMeasure α.snd := ⟨(hle _).trans_lt (measure_lt_top _ _)⟩
  let : IsFiniteMeasure R := ⟨(Measure.sub_le _).trans_lt (measure_lt_top _ _)⟩
  have e : R univ = 1-c := by
    unfold R
    rw [Measure.sub_apply MeasurableSet.univ hle,measure_univ,hm]
  refine ⟨(μ : Measure X).prod R + α,?_,?_,?_⟩
  · rw [Measure.fst_add,ha,Measure.fst,Measure.map_fst_prod,e,← add_smul]
    have hc := hle univ
    rw [hm,measure_univ] at hc
    rw [tsub_add_cancel_of_le hc,one_smul]
  · rw [Measure.snd_add,Measure.snd_prod]
    exact Measure.sub_add_cancel_of_le hle
  · rw [add_apply,hf,add_zero]
    apply (measure_mono (subset_univ _)).trans
    rw [← Set.univ_prod_univ,Measure.prod_prod,measure_univ,one_mul,e]

theorem joint (ht : Tendsto μn atTop (𝓝 μ)) (hk : IsCompact S)
    (hs : ∀ᵐ x ∂(μ : Measure X), x ∈ S) (he : 0 < ε) (hc : c < 1) :
    ∀ᶠ n in atTop, ∃ γ : Measure (X × X), γ.fst = μ ∧ γ.snd = μn n ∧ γ (far X ε) ≤ 1-c := by
  choose r hr hb using fun x : X => exists_null_frontier_thickening (μ : Measure X)
    {x} (show (0:ℝ) < ε/2 by positivity)
  simp only [thickening_singleton] at hb
  let U := fun x : X => ball x (r x)
  obtain ⟨I,hI⟩ := hk.elim_finite_subcover U (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (hr x).1⟩)
  have hd (x) (p) (hp : p ∈ U x) (q) (hq : q ∈ U x) : dist p q < ε := by
    have a := mem_ball.mp hp
    have b := mem_ball.mp hq
    linarith [dist_triangle_right p q x,(hr x).2]
  filter_upwards [(finite_match ht hc U (fun _ => isOpen_ball) hb hd I).2] with n h
  exact join h (hs.mono fun _ hx => hI hx)

def err (n : ℕ) := (2:ℝ≥0∞)⁻¹ ^ n
def scale (n : ℕ) := 1 / ((n:ℝ)+1)

theorem joint_subseq (ht : Tendsto μn atTop (𝓝 μ)) (hk : IsCompact S)
    (hs : ∀ᵐ x ∂(μ : Measure X), x ∈ S) :
    ∃ (j : ℕ → ℕ) (γ : ℕ → Measure (X × X)), StrictMono j ∧
      ∀ k, (γ k).fst = μ ∧ (γ k).snd = μn (j k) ∧ γ k (far X (scale k)) ≤ err k := by
  have h (k : ℕ) : ∀ᶠ n in atTop, ∃ γ : Measure (X × X), γ.fst = μ ∧
      γ.snd = μn n ∧ γ (far X (scale k)) ≤ err k := by
    have hpos : 0 < err k := pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
    have hl : 1 - err k < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
    filter_upwards [joint ht hk hs (show 0 < scale k by unfold scale; positivity) hl] with n hn
    obtain ⟨γ,h₁,h₂,h₃⟩ := hn
    exact ⟨γ,h₁,h₂,h₃.trans tsub_tsub_le⟩
  obtain ⟨j,hj,hj'⟩ := Filter.extraction_forall_of_eventually h
  choose γ hγ using hj'
  exact ⟨j,γ,hj,hγ⟩

end
end BLBC.Manuscript.Coupling
