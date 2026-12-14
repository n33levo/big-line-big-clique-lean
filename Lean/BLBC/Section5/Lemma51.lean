import Proof.Tests
import BLBC.Section5.Vector

/-!
# Lemma 5.1 of the manuscript

Adjoin the rational piecewise linear family, both coordinates and the ramps before
extracting the common subsequence. All the rank measures below are obtained
from the original pair limit by disintegration over planar area.
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset BoundedContinuousFunction
open scoped NNReal
noncomputable section

abbrev Augment (ι : Type) := ι ⊕ Bool ⊕ (ℚ × ℕ) ⊕ RationalPL.Code

variable {ι : Type}

def augment (f : ι → ℝ →ᵇ ℝ) : Augment ι → ℝ →ᵇ ℝ
  | .inl i => f i
  | .inr (.inl b) => coord b
  | .inr (.inr (.inl p)) => ramp p.1 p.2
  | .inr (.inr (.inr s)) => RationalPL.test s

def augmentK (K : ι → ℝ≥0) : Augment ι → ℝ≥0
  | .inl i => K i
  | .inr (.inl _) => 1
  | .inr (.inr (.inl p)) => p.2
  | .inr (.inr (.inr s)) => RationalPL.total s.2

lemma augment_lip {f : ι → ℝ →ᵇ ℝ} {K : ι → ℝ≥0}
    (hf : ∀ i, LipschitzOnWith (K i) (f i) (Set.Icc 0 1)) :
    ∀ i, LipschitzOnWith (augmentK K i) (augment f i) (Set.Icc 0 1)
  | .inl i => hf i
  | .inr (.inl b) => (coord_lip b).lipschitzOnWith
  | .inr (.inr (.inl p)) => (ramp_lip p.1 p.2).lipschitzOnWith
  | .inr (.inr (.inr s)) => (RationalPL.test_lip s).lipschitzOnWith

lemma identify_moments {κ : Measure Pt} (f : ι → ℝ →ᵇ ℝ) (v : Augment ι → Pt)
    (hc : ∀ b : Bool, v (.inr (.inl b)) = if b then (0,1) else (1,0))
    (h : ∀ i j, bracket κ (augment f i) (augment f j) = det2 (v i) (v j)) :
    ∀ i, moment κ (augment f i) = v i := by
  intro i
  have h₁ := h i (.inr (.inl true))
  have h₂ := h (.inr (.inl false)) i
  rw [hc true] at h₁
  rw [hc false] at h₂
  simp only [det2,ite_true,Bool.false_eq_true,ite_false,mul_one,mul_zero,one_mul,zero_mul,
    sub_zero] at h₁ h₂
  exact Prod.ext h₁ h₂

lemma identify_rectangles {κ : Measure Pt} [IsFiniteMeasure κ] (f : ι → ℝ →ᵇ ℝ)
    (v : Augment ι → Pt)
    (hc : ∀ b : Bool, v (.inr (.inl b)) = if b then (0,1) else (1,0))
    (h : ∀ i j, bracket κ (augment f i) (augment f j) = det2 (v i) (v j)) :
    Rectangles κ := by
  have hm := identify_moments f v hc h
  apply rectangles_of_ramps ((hm (.inr (.inl false))).trans (hc false))
  intro a n b m
  let i : Augment ι := .inr (.inr (.inl (a,n)))
  let j : Augment ι := .inr (.inr (.inl (b,m)))
  exact (h i j).trans (congrArg₂ det2 (hm i).symm (hm j).symm)

/-- Both identities of Lemma 5.1, with a common subsequence, the actual
prefix functions, and the actual signed measures and their products. -/
theorem lemma_5_1 {L : ℕ} {A : ℕ → Finset Pt} {μ : FiniteMeasure PairMark}
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hL : ∀ n, LineBound (A n) L)
    (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 μ)) [Countable ι]
    (f : ι → ℝ →ᵇ ℝ) (K : ι → ℝ≥0)
    (hf : ∀ i, LipschitzOnWith (K i) (f i) (Set.Icc 0 1)) :
    ∃ (ψ : ℕ → ℕ) (F : ι → C(Pt,ℝ)), StrictMono ψ ∧
      (∀ i, LipschitzWith (‖f i‖₊ + 2*K i) (F i)) ∧
      (∀ i, ∀ S : Set Pt, IsCompact S → S ⊆ Ω →
        TendstoUniformlyOn (fun n => potential (A (ψ n)) (f i)) (F i) atTop S) ∧
      ∀ᵐ q ∂volume.restrict Ω,
        (∀ i, DifferentiableAt ℝ (F i) q ∧
          partials (F i) q = vectorIntegral (derivative (pairAt μ q)) (f i)) ∧
        Rectangles (pairAt μ q) ∧
        (exterior (derivative (pairAt μ q))).restrict {p | p.1 < p.2} =
          (pairAt μ q).toSignedMeasure := by
  obtain ⟨ψ,F,hψ,hF,hl,hd⟩ :=
    pointwise_determinants hn hL hμ (augment f) (augmentK K) (augment_lip hf)
  refine ⟨ψ,fun i => F (.inl i),hψ,fun i => hF (.inl i),fun i => hl (.inl i),?_⟩
  have ho := pairAt_order (ordered_ae (rank_marginal hn hμ)) (area_identity hL hn hμ)
  filter_upwards [hd,ho,ae_restrict_mem omega_open.measurableSet] with q hq hp hΩ
  let v := fun i => partials (F i) q
  have hc (b : Bool) : v (.inr (.inl b)) = if b then (0,1) else (1,0) :=
    coord_partials (A := A ∘ ψ) (hn.comp hψ.tendsto_atTop) b (hl (.inr (.inl b))) hΩ
  have hr := identify_rectangles f v hc hq.2
  refine ⟨fun i => ⟨hq.1 (.inl i),?_⟩,hr,exterior_restrict hr hp⟩
  rw [vectorIntegral_eq]
  exact (identify_moments f v hc hq.2 (.inl i)).symm

/-- The rank identity does not require any prescribed family of tests. -/
theorem rectangles_ae {L : ℕ} {A : ℕ → Finset Pt} {μ : FiniteMeasure PairMark}
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hL : ∀ n, LineBound (A n) L)
    (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 μ)) :
    ∀ᵐ q ∂volume.restrict Ω, Rectangles (pairAt μ q) := by
  obtain ⟨_,_,_,_,_,h⟩ := lemma_5_1 hn hL hμ coord (fun _ => 1)
    (fun b => (coord_lip b).lipschitzOnWith)
  exact h.mono fun _ hq => hq.2.1

end
end BLBC.Sweep
