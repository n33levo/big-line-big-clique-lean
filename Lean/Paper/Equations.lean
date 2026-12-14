import Paper.Four

/-! Choose a common full-measure set for the four equations at zero.
Each equation there holds for every intercept by continuity. -/
namespace BLBC.Sweep.Fields.Paper
open Classical MeasureTheory Filter Topology Set Metric Second Manuscript
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 3200
variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {f w : Pt → Pt} {n : ℕ} {a c : ℝ}


def eqn (S : Set ℝ) (n : ℕ) (J : ℝ → Row) :=
  ∀ a ∈ inner n, ∀ u ∈ S, ∀ v ∈ S, ∀ x ∈ S, Balance u v x (J a) 0

def equations (S : Set ℝ) (n : ℕ) (U V : Row) :=
  eqn S n (J0 U V) ∧ eqn S n (J1 U V) ∧ eqn S n (J2 U V) ∧ eqn S n (J3 U V)

omit [NullSingletonClass ξ] [IsProbabilityMeasure ξ] in
lemma one_equation {R : Set ℝ} (hR : ∀ᵐ x ∂ξ, x ∈ R) {J : ℝ → Row}
    (h : ∀ a ∈ inner n, atZero ξ (J a))
    (hc : ∀ x ∈ R, Continuous (fun a => J a x 0)) :
    ∃ S : Set ℝ, (∀ᵐ x ∂ξ, x ∈ S) ∧ eqn S n J := by
  let T := fun x (z : Pt) => J z.1 x 0
  have ht : strip n ⊆ closure {z : Pt | ∃ p, ∀ᵐ x ∂ξ, T x z = line p x} :=
    extend_parameters fun a ha => ae_of_all _ fun _ _ => h a ha
  obtain ⟨S,hS,_,he⟩ := full_set T hR (fun t hh => (hc t hh).comp continuous_fst) ht
  exact ⟨S,hS,fun a ha u hu v hv x hx => he u hu v hv x hx (a,0) ⟨ha,in_slopes _⟩⟩

lemma eqn.mono {S R : Set ℝ} {J : ℝ → Row} (he : eqn S n J) (hs : R ⊆ S) : eqn R n J :=
  fun a ha u hu v hv x hx => he a ha u (hs hu) v (hs hv) x (hs hx)


end
end BLBC.Sweep.Fields.Paper
