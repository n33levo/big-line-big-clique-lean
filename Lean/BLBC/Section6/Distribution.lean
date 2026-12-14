import BLBC.Section6.CDF

/-!
# Rational levels determine a uniform conditional height law
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section

lemma lower_clip {t a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ q : ℚ, 0 < q → q ≤ 1 → (q:ℝ) < t → q * a ≤ b) : a * clip t ≤ b := by
  rcases ha.eq_or_lt with he|hp
  · simpa [← he] using hb
  by_contra! hlt
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ((div_lt_iff₀' hp).mpr hlt)
  have hq₀ := (div_nonneg hb hp.le).trans_lt hq
  have ht : (q:ℝ) < t := (lt_max_iff.mp (lt_of_lt_of_le hq'
    (show clip t ≤ max t 0 from min_le_left _ _))).resolve_right hq₀.not_gt
  have hq₁ := hq'.trans_le (clip_mem _).2
  exact (h q (by exact_mod_cast hq₀) (by exact_mod_cast hq₁.le) ht).not_gt
    ((div_lt_iff₀ hp).mp hq)

lemma upper_clip {t a b : ℝ} (ha : 0 ≤ a) (h₁ : b ≤ a)
    (h : ∀ q : ℚ, 0 < q → q ≤ 1 → t < (q:ℝ) → b ≤ q * a) : b ≤ a * clip t := by
  rcases ha.eq_or_lt with he|hp
  · simpa [← he] using h₁
  by_contra! hlt
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ((lt_div_iff₀' hp).mpr hlt)
  have hq₀ := (clip_mem _).1.trans_lt hq
  have hq₁ := hq'.trans_le ((div_le_one hp).mpr h₁)
  have ht := (le_max_left t 0).trans_lt
    ((min_lt_iff.mp (show min (max t 0) 1 < (q:ℝ) from hq)).resolve_right hq₁.not_gt)
  exact (h q (by exact_mod_cast hq₀) (by exact_mod_cast hq₁.le) ht).not_gt
    ((lt_div_iff₀ hp).mp hq')

lemma real_to_measure_le {μ ν : Measure Pt} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S T : Set Pt} (h : μ.real S ≤ ν.real T) : μ S ≤ ν T := by
  rw [← ofReal_measureReal (μ := μ),← ofReal_measureReal (μ := ν)]
  exact ENNReal.ofReal_le_ofReal h

theorem distribution {μ : Measure Pt} {ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hl : ∀ (r t : ℝ) (q : ℚ), 0 < q → q ≤ 1 → (q:ℝ) < t →
      q * ν.real (Iic r) ≤ μ.real (Iic r ×ˢ Iic t))
    (hu : ∀ (r t : ℝ) (q : ℚ), 0 < q → q ≤ 1 → t < (q:ℝ) →
      μ.real (Iio r ×ˢ Iio t) ≤ q * ν.real (Iic r))
    (hb : ∀ r t : ℝ, μ.real (Iio r ×ˢ Iio t) ≤ ν.real (Iic r)) :
    μ = ν.prod unitVolume := by
  apply cdf_ext
  intro r t
  apply le_antisymm
  · refine cdf_upper (fun u v => real_to_measure_le ?_) r t
    rw [measureReal_prod_prod,unitVolume_Iic]
    exact upper_clip measureReal_nonneg (hb u v) (hu u v)
  · apply real_to_measure_le
    rw [measureReal_prod_prod,unitVolume_Iic]
    exact lower_clip measureReal_nonneg measureReal_nonneg (hl r t)

end
end BLBC.Sweep
