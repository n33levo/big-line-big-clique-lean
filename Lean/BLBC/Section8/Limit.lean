import BLBC.Section8.Physical

/-!
# A stationary local limit of the actual second sweep

The same pointwise realization gives vague convergence for all
marked tests, compact-open convergence of all pointed signals and
eventual exclusion of deleted pairs on each bounded window.
No ergodicity or exchange of limits is assumed.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

variable {Q : Set Pt} {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {Δ : ℕ} {m : ProbabilityMeasure Pt} {π : ProbabilityMeasure Process}

theorem local_limit (hc : IsCompact Q) (hv : 0 < volume Q)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hd : ∀ n, DegBound (A n) (D n) Δ)
    (v : ℕ → Pt → Pt) :
    ∃ (m : ProbabilityMeasure Pt) (π : ProbabilityMeasure Process) (φ : ℕ → ℕ),
      (m : Measure Pt) = centers Q ∧ StrictMono φ ∧
      Tendsto (fun n => law m (A (φ n)) (D (φ n)) (v (φ n))) atTop (𝓝 π) ∧
      π.map Prod.fst = m ∧
      (∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process)) ∧
      ∀ᵐ ω ∂(π : Measure Process), ω.1 ∈ Q ∧ validLists ω ∧ clear ω ∧
        IsLocallyFiniteMeasure (counting ω) ∧
        ∃ (j : ℕ → ℕ) (q : ℕ → Pt), Tendsto j atTop atTop ∧ (∀ n, q n ∈ Q) ∧
          Tendsto (fun n => raw (A (j n)) (D (j n)) (v (j n)) (q n)) atTop (𝓝 ω) ∧
          Tendsto q atTop (𝓝 ω.1) ∧
          (∀ F : Marked → ℝ, Continuous F → HasCompactSupport F →
            Tendsto (fun n => ∑ i ∈ pairs (A (j n)),
              F (physical (A (j n)) (D (j n)) (v (j n)) (q n) i)) atTop
              (𝓝 (∫ z, F z ∂counting ω))) ∧
          (∀ i : Test, ∀ K : Set Pt, IsCompact K →
            TendstoUniformlyOn (fun n => (signals (A (j n)) (q n) i).val)
              (ω.2.2 i).val atTop K) ∧
          ∀ R : ℝ, ∀ᶠ n in atTop,
            (hits (A (j n)) (pairs (A (j n))) (closedBall 0 R) (q n)).card ≤
              ∑ h ∈ box R, size ω h ∧
            ∀ i ∈ pairs (A (j n)), ‖site (A (j n)) (q n) i‖ ≤ R →
              ¬ (D (j n)).Adj i.1 i.2 := by
  obtain ⟨m,π,φ,hm,hφ,ht,he,hr⟩ := support_realization hc hv A D v
  have hn' : Tendsto (fun n => (A (φ n)).card) atTop atTop := hn.comp hφ.tendsto_atTop
  have ht' : Tendsto (fun n => law m ((A ∘ φ) n) ((D ∘ φ) n) ((v ∘ φ) n)) atTop (𝓝 π) := ht
  refine ⟨m,π,φ,hm,hφ,ht,he,stationary hm hc hv (A := A ∘ φ) hn' ht',?_⟩
  have hf := finite_ae hm hv (A := A ∘ φ) hn' ht'
  have hc' := no_deletions hm hv (A := A ∘ φ) hn' ht' (fun n => hd (φ n))
  filter_upwards [hr,hf,hc'] with ω hω hw hd'
  obtain ⟨hQ,j,q,hj,hq,hu⟩ := hω
  let a := φ ∘ j
  have hu' : Tendsto (fun n => raw ((A ∘ a) n) ((D ∘ a) n) ((v ∘ a) n) (q n))
      atTop (𝓝 ω) := hu
  have hv' := valid_of_limit hu' hw
  refine ⟨hQ,hv',hd',counting_locally_finite hv',a,q,hφ.tendsto_atTop.comp hj,hq,hu',
    hu'.fst_nhds,?_,signal_convergence hu',bounded_region hu' hw hd'⟩
  intro F hF hK
  exact (vague hu' hw hF hK).congr' (.of_forall fun n =>
    physical_sum (hs (a n)) _ _ _ hF hK)

end
end BLBC.Sweep.Local
