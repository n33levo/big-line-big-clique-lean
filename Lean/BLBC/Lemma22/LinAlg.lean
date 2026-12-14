import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Basic.Real.Basic

/-!
# Full column rank gives a nonsingular square subsystem (Lemma 2.2, step 3, linear-algebra part)
-/

namespace BLBC

open Matrix Module

/-- If `J` (rows `m`, columns `n`) has trivial kernel, some choice of `|n|` rows gives a
nonsingular square submatrix. -/
theorem exists_square_submatrix {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℝ) (hJ : ∀ δ : n → ℝ, J *ᵥ δ = 0 → δ = 0) :
    ∃ e : n → m, (J.submatrix e id).det ≠ 0 := by
  classical
  have hinj : Function.Injective J.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro δ hδ; exact hJ δ hδ
  have hrank : J.rank = Fintype.card n := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, finrank_fintype_fun_eq_card]
  have hspan : Submodule.span ℝ (Set.range J.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_row, hrank, finrank_fintype_fun_eq_card]
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ J.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = Fintype.card n := by
    rw [linearIndependent_iff_card_eq_finrank_span.1 hli, Set.finrank, hsp, hspan, finrank_top,
      finrank_fintype_fun_eq_card]
  let e₀ : n ≃ κ := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e₀, ?_⟩
  have hli' : LinearIndependent ℝ (J.submatrix (a ∘ e₀) id).row := by
    have := hli.comp e₀ e₀.injective
    convert this using 1
    ext i j
    rfl
  rw [linearIndependent_row_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hli'
  exact hli'

end BLBC
