import Manuscript.EuclideanLimit
import Submission.Route

/-! Carry the Euclidean order statistic, tightness and open residual tube
from §8 to the second sweep and the affine law. -/
namespace BLBC.Sweep.Paper
open MeasureTheory Filter Topology Set Finset Classical
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 900000
variable {L Δ t : ℕ}

lemma positive {B : ℕ} (hb : 0 < B) (L : ℕ) :
    0 < 1/(divisor B L : ℝ) := one_div_pos.mpr (by exact_mod_cast divisor_pos hb L)

theorem normalized_sequence (hp : Pred t) (hu : UnboundedNonrigid L t Δ) :
    ∃ (B : ℕ) (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (w : ℕ → Pt → Pt)
      (ξ : Measure ℝ) (ν : ProbabilityMeasure Pt), 0 < B ∧ ThmBound L t Δ B ∧
      (∀ n, Admissible L t Δ (A n) (D n)) ∧
      (∀ n, IsMotion (A n) (w n) ∧ Manuscript.Euclidean.Quantile (A n) (w n)
        (Manuscript.orderStat (A n).card (1/(divisor B L : ℝ)))) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      (∀ n, ∀ p ∈ A n, p ∈ square) ∧ (∀ n, InjOn Prod.fst (A n : Set Pt)) ∧
      IsProbabilityMeasure ξ ∧ NullSingletonClass ξ ∧ (∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) ∧
      (ν : Measure Pt) = ξ.prod unitVolume ∧
      Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν) := by
  obtain ⟨m,hm⟩ := hp L Δ
  obtain ⟨A,D,w,ξ,ν,ha,hw,hn,hq,hi,hξ,hd,hm',he,ht⟩ := submitted_projective_normalization hp hu
  let B := m+1
  have hB : ThmBound L t Δ B := hm.mono (Nat.le_succ _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hn.eventually (eventually_ge_atTop (4*B*(L+2*Δ+3))))
  let φ := fun n => n+N
  have hφ : Tendsto φ atTop atTop := tendsto_add_atTop_nat N
  choose v hv using fun n => Manuscript.Euclidean.lemma_8_1 hB (Nat.succ_pos _)
    (positive (Nat.succ_pos _) L) (Manuscript.allowed (Nat.succ_pos _) L) (ha (φ n)) (hw (φ n))
    (hN _ (Nat.le_add_left N n))
  exact ⟨B,A ∘ φ,D ∘ φ,v,ξ,ν,Nat.succ_pos _,hB,fun n => ha _,hv,hn.comp hφ,fun n => hq _,
    fun n => hi _,hξ,hd,hm',he,ht.comp hφ⟩


end
end BLBC.Sweep.Paper

namespace BLBC.Sweep.Paper
open MeasureTheory Filter Topology Set
open scoped ProbabilityTheory
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

theorem joint_limit {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedNonrigid L t Δ) :
    ∃ (B : ℕ) (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (w : ℕ → Pt → Pt)
      (ξ : Measure ℝ) (ν : ProbabilityMeasure Pt) (μ : ProbabilityMeasure (Pt × Pt)),
      0 < B ∧ ThmBound L t Δ B ∧
      (∀ n, Admissible L t Δ (A n) (D n)) ∧
      (∀ n, IsMotion (A n) (w n) ∧ Manuscript.Euclidean.Quantile (A n) (w n)
        (Manuscript.orderStat (A n).card (1/(divisor B L : ℝ)))) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      (∀ n, ∀ p ∈ A n, p ∈ square) ∧ (∀ n, InjOn Prod.fst (A n : Set Pt)) ∧
      IsProbabilityMeasure ξ ∧ NullSingletonClass ξ ∧ (∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) ∧
      (ν : Measure Pt) = ξ.prod unitVolume ∧
      Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν) ∧
      Tendsto (fun n => joint (A n) (w n)) atTop (𝓝 μ) ∧
      (μ : Measure (Pt × Pt)).fst = ξ.prod unitVolume ∧
      (ξ.prod unitVolume) ⊗ₘ (μ : Measure (Pt × Pt)).condKernel = (μ : Measure (Pt × Pt)) ∧
      (∀ M, (μ : Measure (Pt × Pt)) (Manuscript.Euclidean.residualTube M) < 1) ∧
      ∀ M, ¬ (∀ᵐ z ∂(μ : Measure (Pt × Pt)), z.2 = asField M z.1) := by
  obtain ⟨B,A,D,w,ξ,ν,hb,hB,ha,hw,hn,hq,hi,hξ,hd,hm,he,ht⟩ := normalized_sequence hp hu
  obtain ⟨μ,φ,hφ,hμ⟩ := joint_subsequence (Manuscript.Euclidean.lemma_8_2 (positive hb L)
    (Manuscript.allowed hb L) hB hb ha hw hn hq he ht).2
  have hφ' := hφ.tendsto_atTop
  have hn' : Tendsto (fun n => (A (φ n)).card) atTop atTop := hn.comp hφ'
  have hs : Tendsto (fun n => empirical (A (φ n)) id) atTop (𝓝 ν) := ht.comp hφ'
  have hf := (joint_position hn' hs hμ).trans he
  have hv (n) := (hw (φ n)).2
  refine ⟨B,A ∘ φ,D ∘ φ,w ∘ φ,ξ,ν,μ,hb,hB,fun n => ha _,fun n => hw _,hn',fun n => hq _,
    fun n => hi _,hξ,hd,hm,he,hs,hμ,hf,?_,Manuscript.Euclidean.limit_tube (positive hb L) hn' hv hμ,
    Manuscript.Euclidean.lemma_8_3 (positive hb L) hn' hv hμ⟩
  rw [← hf,Measure.disintegrate]

end
end BLBC.Sweep.Paper

namespace BLBC.Sweep.Paper
open MeasureTheory Filter Topology Set Metric Second
open scoped ProbabilityTheory
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

theorem second_sweep {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedNonrigid L t Δ) :
    ∃ (B : ℕ) (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (w : ℕ → Pt → Pt)
      (ξ : Measure ℝ) (ν : ProbabilityMeasure Pt) (μ : ProbabilityMeasure (Pt × Pt)),
      0 < B ∧ ThmBound L t Δ B ∧
      (∀ n, Admissible L t Δ (A n) (D n)) ∧
      (∀ n, IsMotion (A n) (w n) ∧ Manuscript.Euclidean.Quantile (A n) (w n)
        (Manuscript.orderStat (A n).card (1/(divisor B L : ℝ)))) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      (∀ n, ∀ p ∈ A n, p ∈ square) ∧ (∀ n, InjOn Prod.fst (A n : Set Pt)) ∧
      IsProbabilityMeasure ξ ∧ NullSingletonClass ξ ∧ (∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) ∧
      (ν : Measure Pt) = ξ.prod unitVolume ∧
      Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν) ∧
      Tendsto (fun n => joint (A n) (w n)) atTop (𝓝 μ) ∧
      (μ : Measure (Pt × Pt)).fst = ξ.prod unitVolume ∧
      (ξ.prod unitVolume) ⊗ₘ (μ : Measure (Pt × Pt)).condKernel = (μ : Measure (Pt × Pt)) ∧
      (∀ M, (μ : Measure (Pt × Pt)) (Manuscript.Euclidean.residualTube M) < 1) ∧
      (∀ M, ¬ (∀ᵐ z ∂(μ : Measure (Pt × Pt)), z.2 = asField M z.1)) ∧
      0 < detA ξ ∧ IsOpen (linear ξ '' domain) ∧
      Tendsto (fun n => empiricalPairs (A n) (w n)) atTop (𝓝 (fullLimit ξ μ)) ∧
      ∀ Q : Set Pt, IsCompact Q → Convex ℝ Q → Q ⊆ linear ξ '' domain →
        (∃ δ > 0, cthickening δ Q ⊆ linear ξ '' domain ∧
          ∀ᶠ n in atTop, cthickening δ Q ⊆ polygon (A n)) ∧
        ∃ m : FiniteMeasure PairData, (m : Measure PairData) =
          (pairLaw ξ (μ : Measure Label).condKernel).restrict (over Q) ∧
          Tendsto (fun n => (empiricalPairs (A n) (w n)).restrict (over Q)) atTop (𝓝 m) := by
  obtain ⟨B,A,D,w,ξ,ν,μ,hb,hB,ha,hw,hn,hs,hi,hξ,hd,hm,he,ht,hμ,hf,hj,hr,hg⟩ := joint_limit hp hu
  have hpos := det_pos hm
  refine ⟨B,A,D,w,ξ,ν,μ,hb,hB,ha,hw,hn,hs,hi,hξ,hd,hm,he,ht,hμ,hf,hj,hr,hg,hpos,
    region_open hpos,pairs_limit he hf hm hn ht hμ hi,?_⟩
  exact fun Q hc hv hq => ⟨enlarged_contains hm he hn ht hs hc hq,
    mean_law he hj hm hn ht hμ hi hc.isClosed hv hq⟩

end
end BLBC.Sweep.Paper

namespace BLBC.Sweep.Layers.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
open Local Second
open ProbabilityTheory
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

theorem affine_and_exclusion {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedNonrigid L t Δ) :
    ∃ (ξ : Measure ℝ) (κ : VelocityKernel) (f : Pt → Pt),
      IsProbabilityMeasure ξ ∧ NullSingletonClass ξ ∧ (∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) ∧
      IsMarkovKernel κ ∧ Measurable f ∧ AffineLaw ξ κ f ∧
      ∀ M, ¬ (∀ᵐ z ∂(ξ.prod unitVolume) ⊗ₘ κ, z.2 = asField M z.1) := by
  obtain ⟨B,A,D,w,ξ,ν,μ,hb,hB,ha,hw,hn,hs,hi,hξ,hd,hm,he,ht,_,_,hj,_,hg,hpos,_,hl,hQ⟩ :=
    BLBC.Sweep.Paper.second_sweep hp hu
  let κ := (μ : Measure Label).condKernel
  refine ⟨ξ,κ,coefficients ξ κ,hξ,hd,hm,inferInstance,coefficients_meas ξ κ,?_,?_⟩
  · apply affine_law hpos
    intro Q hc hv hconv hsub
    obtain ⟨δ,hδ,_,hin⟩ := (hQ Q hc hconv hsub).1
    obtain ⟨π,φ,hφ,hc',_,_,havg,_,hω⟩ :=
      lemma_8_3 hc hv hconv hsub hn hi hs hB hb ha hδ hin hj hm hl
    have hh := good_component (π := π) (ξ := ξ) (by
      filter_upwards [hω] with ω h
      exact ⟨h.2.1,h.2.2.2.1⟩)
    apply fits_on_region hm hc' hc havg
    filter_upwards [hω,hh] with ω h ho
    obtain ⟨hq,hval,_,hproper,_,hr,hfin,hplane,hpair,hcomp,_⟩ := h
    obtain ⟨s⟩ := scene_exists hp hB ha (fun n => (hw n).1) hi hs hn hm he ht hδ hin
      hsub hq hr hval hproper hφ hcomp
    exact ⟨hpair,component_line s hplane hpair ho⟩
  · unfold κ
    rw [hj]
    exact hg

end
end BLBC.Sweep.Layers.Paper
