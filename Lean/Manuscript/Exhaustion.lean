import Manuscript.LocalField

/-! Polynomial uniqueness on overlapping strips, followed by exhaustion. -/
namespace BLBC.Sweep.Fields.Manuscript
open Classical MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000
open Layers Second ProbabilityTheory

variable {ξ : Measure ℝ} {f w : Pt → Pt} {x y u v a b c d r M : ℝ}

section
open Polynomial Matrix
def polys (A : Mat) (p q : Polynomial ℝ) :=
  let h := fun j => C (A j 0)*p + C (A j 1)*q + C (A j 2)
  (h 0 - h 2 * p, h 1 - h 2 * q)

lemma evaluation (A : Mat) (p q : Polynomial ℝ) (z : ℝ) :
    (eval z (polys A p q).1,eval z (polys A p q).2) =
      asField A (eval z p,eval z q) := by
  change _ = affineVelocity _ (A *ᵥ hom _)
  ext <;> simp [polys,affineVelocity,hom,mulVec,dotProduct,Fin.sum_univ_three]

lemma polynomial_identity {A B : Mat} (p q : Polynomial ℝ) {S : Set ℝ}
    (hs : S.Infinite)
    (h : ∀ z ∈ S, asField A (eval z p,eval z q) = asField B (eval z p,eval z q)) :
    ∀ z, asField A (eval z p,eval z q) = asField B (eval z p,eval z q) := by
  simp_rw [← evaluation] at h ⊢
  have he : polys A p q = polys B p q := by
    apply Prod.ext
    · apply Polynomial.eq_of_infinite_eval_eq
      exact hs.mono fun z hz => congrArg Prod.fst (h z hz)
    · apply Polynomial.eq_of_infinite_eval_eq
      exact hs.mono fun z hz => congrArg Prod.snd (h z hz)
  rw [he]; exact fun _ => rfl

theorem unique_fields [IsProbabilityMeasure ξ] [NullSingletonClass ξ] {A B : Mat}
    (h : ∀ᵐ x ∂ξ, ∀ᵐ y ∂(volume : Measure ℝ), y ∈ inner 0 →
      asField A (x,y) = asField B (x,y)) : asField A = asField B := by
  let S := {x | ∀ᵐ y ∂(volume : Measure ℝ), y ∈ inner 0 → asField A (x,y) = asField B (x,y)}
  have hs : S.Infinite := typical_infinite h
  have hx (x) (hx : x ∈ S) (y : ℝ) : asField A (x,y) = asField B (x,y) := by
    let T := {t | asField A (x,t) = asField B (x,t)}
    have ht : T.Infinite := by
      intro hf
      have hn : volume (inner 0) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hx,hf.countable.ae_notMem volume] with t hh he h'
        exact he (hh h')
      exact (isOpen_Ioo.measure_pos (volume : Measure ℝ)
        (show (inner 0).Nonempty from ⟨_,center_inner 0⟩)).ne' hn
    have e := polynomial_identity (A := A) (B := B) (C x) Polynomial.X ht (by
      intro z hz; simpa using (show asField A (x,z) = asField B (x,z) from hz)) y
    simpa using e
  funext z
  have e := polynomial_identity (A := A) (B := B) Polynomial.X (C z.2) hs
    (by intro x h'; simpa using hx x h' z.2) z.1
  simpa using e

end


end
end BLBC.Sweep.Fields.Manuscript
