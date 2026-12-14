import BLBC.Section8.Batch
import BLBC.Section8.Dense

/-!
# Joint convergence on rational lattice squares and of all pointed signals
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Spatial

def squareSample (ω : Process) (d : ℕ) (g : Grid) (n : ℕ) :=
  batch ω (width d n • g) (width d n)

def OnSquares (ω : Process) (φ : ℕ → ℕ) (ν : Measure Details) :=
  ∀ (d : ℕ) (g : Grid) (f : C(Details,ℝ)),
    Tendsto (fun k => ∫ x, f x ∂(squareSample ω d g (φ k) : Measure Details)) atTop
      (𝓝 (∫ x, f x ∂ν))

def OnCompacts (ω : Process) (φ : ℕ → ℕ) (G : Test → Pt) :=
  ∀ (i : Test) (K : Set Pt), IsCompact K →
    TendstoUniformlyOn (fun k => blow i ω (φ k).factorial) (evalGrad (G i)) atTop K

variable {π : ProbabilityMeasure Process} [IsFiniteMeasure (average π)]
  (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))

include ht in
theorem squares_after {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂(π : Measure Process), OnSquares ω (φ ∘ ψ) (component π ω) := by
  let I := ℕ × Grid × ℕ
  let a := fun (p : I) n => width p.1 (φ n)
  have ha (p : I) : Tendsto (a p) atTop atTop := (width_limit _).comp hφ.tendsto_atTop
  obtain ⟨ψ,hψ,hw⟩ := Spatial.averaging ht shift_zero shift_add
    (fun p : I => readCell (checks p.2.2)) (fun p => readCell_int (population_int (π := π)) _)
    a a (fun p n => a p n • p.2.1) ha ha
  refine ⟨ψ,hψ,?_⟩
  have hce := ae_all_iff.mpr (fun j => component_condExp (π := π) (checks j))
  filter_upwards [hw,hce,component_finite] with ω hω he hf d g f
  let ν := fun k => (squareSample ω d g ((φ ∘ ψ) k) : Measure Details)
  let _ : ∀ k, IsFiniteMeasure (ν k) := fun k =>
    (squareSample ω d g ((φ ∘ ψ) k)).property
  refine continuous_tests (ν := ν) (μ := component π ω) ?_ f
  intro j
  rw [← he j]
  exact (hω (d,g,j)).congr' (.of_forall fun k => (batch_integral ω _ _ (checks j)).symm)

include ht in
theorem joint_averages :
    ∃ (G : Test → Process → Pt) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ i, Measurable (G i)) ∧
      ∀ᵐ ω ∂(π : Measure Process), IsFiniteMeasure (component π ω) ∧
        OnSquares ω φ (component π ω) ∧ OnCompacts ω φ (fun i => G i ω) := by
  obtain ⟨G,φ,hφ,hG,h₁⟩ := linear_limits ht
  obtain ⟨ψ,hψ,h₂⟩ := squares_after ht hφ
  refine ⟨G,φ ∘ ψ,hφ.comp hψ,hG,?_⟩
  filter_upwards [component_finite,h₁,h₂] with ω hc hu hm
  exact ⟨hc,hm,fun i K hK s hs => hψ.tendsto_atTop.eventually (hu i K hK s hs)⟩

end
end BLBC.Sweep.Local

