import BLBC.Lift
import Mathlib.Analysis.Real.Sqrt

/-!
# Section 9, finite ingredients

Two finite steps of §9 that feed Lemma 3.1 and the separation argument:

* `transverse_interpolation`: along a non-vertical line of slope `c'`, equation `(2.1)` says
  exactly that the transverse velocity `u_{c'}(w) = w⁽²⁾ - c' w⁽¹⁾` of a blocker is the affine
  interpolation of the transverse velocities of the endpoints, with the blocker's ratio `θ`.
  (Passing to the limit, this is the 3D open-segment hypothesis (3) of Lemma 3.1 for the lift
  `(x, H, u)`.)
* `separator_xu`: a weak affine separator of two layers in the `(x, H)`-plane, together with
  the plane relation `u = a + b x + c H` from Lemma 3.1, yields a unit affine functional
  `s + t x + v u` weakly separating the layers in the `(x, u)`-plane (equation `(9.4)`).

The group-size bound of §9.3 is `card_lt_of_surv` in `BLBC/Lift.lean`.
-/

namespace BLBC

/-- The transverse coordinate `u_c(w) = w⁽²⁾ - c w⁽¹⁾`. -/
def transverse (c : ℝ) (w : Pt) : ℝ := w.2 - c * w.1

/-- **Transverse interpolation along a line.** -/
theorem transverse_interpolation {P : Finset Pt} {w : Pt → Pt} (hw : IsMotion P w)
    {i j s : Pt} (hi : i ∈ P) (hj : j ∈ P) (hs : s ∈ P) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    (hsij : s = (1 - θ) • i + θ • j) (hx : i.1 ≠ j.1) :
    transverse ((j.2 - i.2) / (j.1 - i.1)) (w s) =
      (1 - θ) * transverse ((j.2 - i.2) / (j.1 - i.1)) (w i) +
        θ * transverse ((j.2 - i.2) / (j.1 - i.1)) (w j) := by
  have hmot := hw i hi j hj s hs θ h0 h1 hsij
  have hne : j.1 - i.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  unfold det2 at hmot
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hmot
  unfold transverse
  field_simp
  linear_combination hmot

/-- Normalizing a nonzero affine functional on `ℝ²` to unit coefficient vector. -/
theorem exists_unit_separator {ι : Type*} (lower upper : Finset ι) (x u : ι → ℝ)
    (s t v : ℝ) (hne : s ≠ 0 ∨ t ≠ 0 ∨ v ≠ 0)
    (hlow : ∀ i ∈ lower, s + t * x i + v * u i ≤ 0)
    (hup : ∀ i ∈ upper, 0 ≤ s + t * x i + v * u i) :
    ∃ s' t' v' : ℝ, s' ^ 2 + t' ^ 2 + v' ^ 2 = 1 ∧
      (∀ i ∈ lower, s' + t' * x i + v' * u i ≤ 0) ∧
      (∀ i ∈ upper, 0 ≤ s' + t' * x i + v' * u i) := by
  have hpos : 0 < s ^ 2 + t ^ 2 + v ^ 2 := by
    rcases hne with h | h | h
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
  set r := Real.sqrt (s ^ 2 + t ^ 2 + v ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hpos
  have hr2 : r ^ 2 = s ^ 2 + t ^ 2 + v ^ 2 := Real.sq_sqrt hpos.le
  refine ⟨s / r, t / r, v / r, ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hr2, div_self (ne_of_gt hpos)]
  · intro i hi
    have := hlow i hi
    have e : s / r + t / r * x i + v / r * u i = (s + t * x i + v * u i) / r := by
      field_simp
    rw [e]
    exact div_nonpos_of_nonpos_of_nonneg this hr0.le
  · intro i hi
    have := hup i hi
    have e : s / r + t / r * x i + v / r * u i = (s + t * x i + v * u i) / r := by
      field_simp
    rw [e]
    exact div_nonneg this hr0.le

/-- **Equation (9.4).**  A weak separator in the `(x, H)`-plane and the plane relation of
Lemma 3.1 give a unit weak separator in the `(x, u)`-plane. -/
theorem separator_xu {ι : Type*} [DecidableEq ι] (lower upper : Finset ι) (x H u : ι → ℝ) (α β γ : ℝ)
    (hne : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0)
    (hlow : ∀ i ∈ lower, α + β * x i + γ * H i ≤ 0)
    (hup : ∀ i ∈ upper, 0 ≤ α + β * x i + γ * H i)
    (a b c : ℝ) (hplane : ∀ i ∈ lower ∪ upper, u i = a + b * x i + c * H i) :
    ∃ s t v : ℝ, s ^ 2 + t ^ 2 + v ^ 2 = 1 ∧
      (∀ i ∈ lower, s + t * x i + v * u i ≤ 0) ∧
      (∀ i ∈ upper, 0 ≤ s + t * x i + v * u i) := by
  by_cases hc : c = 0
  · -- all labels satisfy `u = a + b x`; the functional `u - a - b x` vanishes on both layers
    apply exists_unit_separator lower upper x u (-a) (-b) 1 (Or.inr (Or.inr one_ne_zero))
    · intro i hi
      rw [hplane i (Finset.mem_union_left _ hi), hc]; ring_nf; rfl
    · intro i hi
      rw [hplane i (Finset.mem_union_right _ hi), hc]; ring_nf; rfl
  · -- substitute `H = (u - a - b x) / c`
    have hH : ∀ i ∈ lower ∪ upper, H i = (u i - a - b * x i) / c := by
      intro i hi
      rw [hplane i hi]
      field_simp
      ring
    have hne' : (α - γ * a / c) ≠ 0 ∨ (β - γ * b / c) ≠ 0 ∨ γ / c ≠ 0 := by
      by_cases hγ : γ = 0
      · subst hγ
        rcases hne with h | h | h
        · left; simpa using h
        · right; left; simpa using h
        · exact absurd rfl h
      · right; right; exact div_ne_zero hγ hc
    apply exists_unit_separator lower upper x u _ _ _ hne'
    · intro i hi
      have h1 := hlow i hi
      rw [hH i (Finset.mem_union_left _ hi)] at h1
      have e : α - γ * a / c + (β - γ * b / c) * x i + γ / c * u i =
          α + β * x i + γ * ((u i - a - b * x i) / c) := by
        field_simp; ring
      rw [e]; exact h1
    · intro i hi
      have h1 := hup i hi
      rw [hH i (Finset.mem_union_right _ hi)] at h1
      have e : α - γ * a / c + (β - γ * b / c) * x i + γ / c * u i =
          α + β * x i + γ * ((u i - a - b * x i) / c) := by
        field_simp; ring
      rw [e]; exact h1

end BLBC
