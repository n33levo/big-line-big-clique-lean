import Manuscript.Telescope
import Manuscript.Derivative
/-! Rectangular spatial averages of the integrated derivatives.
The long side of each rectangle is one edge of the rational grid.
The short side tends to infinity and is negligible on the long scale. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

open Spatial
variable {ω : Process} {i : Test} {b : Bool} {g : Grid} {a r : ℕ}

lemma sqrt_grows : Tendsto Nat.sqrt atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro k
  exact (eventually_ge_atTop (k*k)).mono fun _ h => Nat.le_sqrt.mpr h

lemma ratio_zero : Tendsto (fun a : ℕ => (a.sqrt:ℝ)/a) atTop (𝓝 0) := by
  have h : Tendsto (fun a : ℕ => 1/(a.sqrt:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp sqrt_grows)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0,sqrt_grows.eventually (eventually_gt_atTop 0)]
    with a ha hb
  rw [div_le_div_iff₀ (by positivity : 0 < (a:ℝ)) (by positivity : 0 < (a.sqrt:ℝ)),one_mul]
  exact_mod_cast Nat.sqrt_le a

def gradient (π : ProbabilityMeasure Process) (i : Test) (b : Bool) :=
  (π : Measure Process)[cellDerivative i b | invariant shift]

lemma gradient_meas (π : ProbabilityMeasure Process) (i : Test) (b : Bool) :
    Measurable (gradient π i b) :=
  (stronglyMeasurable_condExp.measurable.mono (invariant_le shift) le_rfl)

theorem edges (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂(π : Measure Process), ∀ (i : Test) d (g : Grid) b,
      Tendsto (fun k => secant i b (width d (φ k) • g) (width d (φ k)) ω)
        atTop (𝓝 (gradient π i b ω)) := by
  let I := Test × ℕ × Grid × Bool
  let a := fun (p : I) n => width p.2.1 n
  let r := fun (p : I) n => Nat.sqrt (a p n)
  have ha (p : I) : Tendsto (a p) atTop atTop := width_limit _
  have hr (p : I) : Tendsto (r p) atTop atTop := sqrt_grows.comp (ha p)
  have hx (p : I) : Tendsto (fun n => along p.2.2.2 (a p n) (r p n)) atTop atTop := by
    unfold along
    cases e : p.2.2.2 <;> simp only [Bool.false_eq_true,↓reduceIte] <;> first | exact ha _ | exact hr _
  have hy (p : I) : Tendsto (fun n => across p.2.2.2 (a p n) (r p n)) atTop atTop := by
    unfold across
    cases e : p.2.2.2 <;> simp only [Bool.false_eq_true,↓reduceIte] <;> first | exact ha _ | exact hr _
  obtain ⟨φ,hφ,hw⟩ := Spatial.averaging ht shift_zero shift_add
    (fun p : I => flux p.1 p.2.2.2) (fun p => flux_int π _ _)
    (fun p n => along p.2.2.2 (a p n) (r p n))
    (fun p n => across p.2.2.2 (a p n) (r p n))
    (fun p n => a p n • p.2.2.1) hx hy
  simp only [gradient,cellDerivative_eq]
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hw] with ω hω i d g b
  let p : I := (i,d,g,b)
  have h := hω p
  have he := (ratio_zero.comp ((ha p).comp hφ.tendsto_atTop)).const_mul (2*(bound i:ℝ))
  rw [mul_zero] at he
  rw [tendsto_iff_dist_tendsto_zero]
  have h' := he.add (tendsto_iff_dist_tendsto_zero.mp h)
  rw [add_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [((hr p).comp hφ.tendsto_atTop).eventually (eventually_gt_atTop 0)]
    with k hk
  exact (dist_triangle _ _ _).trans (add_le_add_left
    ((dist_comm _ _).le.trans (rect_error i b (a p (φ k) • g) _ hk ω)) _)

end
end BLBC.Sweep.Local.Manuscript
