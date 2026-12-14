import BLBC.Section7.Containment
import BLBC.Section7.Area

/-!
# The second sweep from the induction setup

The same sequence simultaneously realizes the spatial product,
the normalized joint law, the exclusion of projective graphs and
the two-point law (17) on every interior sampling square.
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set Metric Second
open scoped ProbabilityTheory
noncomputable section

theorem second_sweep {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedAdmissible L t Δ) :
    ∃ (B : ℕ) (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (w : ℕ → Pt → Pt)
      (ξ : Measure ℝ) (ν : ProbabilityMeasure Pt) (μ : ProbabilityMeasure (Pt × Pt)),
      0 < B ∧ ThmBound L t Δ B ∧
      (∀ n, Admissible L t Δ (A n) (D n)) ∧
      (∀ n, IsMotion (A n) (w n) ∧ Quantile (A n) (w n) (cutoff B L (A n).card)) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      (∀ n, ∀ p ∈ A n, p ∈ square) ∧ (∀ n, InjOn Prod.fst (A n : Set Pt)) ∧
      IsProbabilityMeasure ξ ∧ NullSingletonClass ξ ∧ (∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) ∧
      (ν : Measure Pt) = ξ.prod unitVolume ∧
      Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν) ∧
      Tendsto (fun n => joint (A n) (w n)) atTop (𝓝 μ) ∧
      (μ : Measure (Pt × Pt)).fst = ξ.prod unitVolume ∧
      (ξ.prod unitVolume) ⊗ₘ (μ : Measure (Pt × Pt)).condKernel = (μ : Measure (Pt × Pt)) ∧
      (∀ M, (μ : Measure (Pt × Pt)) (residualTube M) < 1) ∧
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
end BLBC.Sweep
