import BLBC.Section8.WeakDeficit

/-!
# Removing the margin and disintegrating the resulting inequality

First send the side length to infinity at a fixed margin, and
then the margin to infinity at a fixed abscissa mesh.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


open Spatial

lemma margin_limit {a b c : ℝ}
    (h : ∀ K : ℕ, 0 < K → ∀ R : ℕ,
      (R:ℝ)^2 * a - ((R:ℝ)+2*K)^2 * b ≤ ((R:ℝ)+2*K)^2 * (c/K)) : a ≤ b := by
  have hl (K : ℕ) (hK : 0 < K) : a ≤ b + c/K := by
    have ht : Tendsto (fun R : ℕ => 2 * (K:ℝ) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hi := (((ht.const_add 1).pow 2).mul_const (b+c/K))
    rw [add_zero,one_pow,one_mul] at hi
    apply ge_of_tendsto hi
    filter_upwards [eventually_gt_atTop (0:ℕ)] with R hR
    have hr : (0:ℝ) < R := by positivity
    have e : 1 + 2 * (K:ℝ) / R = (R+2*K:ℝ) / R := by field_simp
    rw [e,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm a]
    linarith only [h K hK R]
  have ht : Tendsto (fun K : ℕ => c / K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hi := ht.const_add b
  rw [add_zero] at hi
  exact ge_of_tendsto hi ((eventually_gt_atTop 0).mono hl)

variable {π : ProbabilityMeasure Process} [IsFiniteMeasure (average π)]

lemma component_le {f g : C(Details,ℝ)}
    (h : ∀ S, MeasurableSet[invariant shift] S →
      (∫ ω in S, readCell f ω ∂(π : Measure Process)) ≤
      ∫ ω in S, readCell g ω ∂(π : Measure Process)) :
    ∀ᵐ ω ∂(π : Measure Process), (∫ z, f z ∂component π ω) ≤ ∫ z, g z ∂component π ω := by
  let μ := (π : Measure Process)
  have hm := invariant_le shift
  have hh : μ[readCell f | invariant shift] ≤ᵐ[μ] μ[readCell g | invariant shift] := by
    apply ae_le_of_ae_le_trim (hm := hm)
    refine ae_le_of_forall_setIntegral_le
      (integrable_condExp.trim hm stronglyMeasurable_condExp)
      (integrable_condExp.trim hm stronglyMeasurable_condExp) ?_
    intro S hs _
    rw [← setIntegral_trim hm stronglyMeasurable_condExp hs,
      ← setIntegral_trim hm stronglyMeasurable_condExp hs,
      setIntegral_condExp hm (readCell_int (population_int (π := π)) f) hs,
      setIntegral_condExp hm (readCell_int (population_int (π := π)) g) hs]
    exact h S hs
  filter_upwards [hh,component_condExp (π := π) f,component_condExp (π := π) g] with ω h₁ hf hg
  exact le_trans hf.symm.le (h₁.trans hg.le)

variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {L t Δ B p : ℕ} {ε : ℝ} {f : C(Ends,ℝ)} {Q : Set Pt}
  {m : ProbabilityMeasure Pt}

theorem paid_limit (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ x ∈ A n, x ∈ square)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hl : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π))
    (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω)
    (hp : 0 < p) (he : 0 ≤ ε)
    (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ 1) (ho : oscillates f p ε) :
    ∀ᵐ ω ∂(π : Measure Process), (∫ z, allTest f z ∂component π ω) ≤
      ∫ z, paid f B ε z ∂component π ω := by
  apply component_le
  intro S hS
  apply margin_limit (c := expense Q p B Δ)
  intro K hK R
  have h := weak_deficit hm hv hx hs hn hB hb ha hl ht hw hp hK he hf hf' ho R
  have hd := deficit_int ht K R B ε f
  refine le_trans ?_ (le_trans (setIntegral_le_integral (s := S) hd
    (ae_of_all _ (fun _ => le_max_right _ _))) h)
  rw [← readBlock_integral ht hS K R,show (R:ℝ)+2*K = ((R+2*K:ℕ):ℝ) by push_cast; rfl,
    ← readBlock_integral ht hS 0 (R+2*K),← integral_sub
      (readBlock_int ht K R _).restrict (readBlock_int ht 0 (R+2*K) _).restrict]
  exact integral_mono (((readBlock_int ht K R _).sub
    (readBlock_int ht 0 (R+2*K) _)).restrict) hd.restrict (fun _ => le_max_left _ _)

end
end BLBC.Sweep.Local

