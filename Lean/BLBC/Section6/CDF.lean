import BLBC.Section6.Empirical
import BLBC.Section5.Tests

/-!
# Determining a joint probability by rational height bounds
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section

def unitVolume : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unitVolume := by
  constructor
  simp [unitVolume,Real.volume_Icc]

lemma unitVolume_Iic (t : ℝ) : unitVolume.real (Iic t) = clip t := by
  have he : Iic t ∩ Icc (0:ℝ) 1 = Icc 0 (min t 1) := by ext; simp [and_left_comm]
  rw [unitVolume,measureReal_restrict_apply measurableSet_Iic,he,measureReal_def,
    Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal']
  change max (min t 1) 0 = min (max t 0) 1
  rw [min_max_distrib_right,min_eq_left zero_le_one]

lemma cdf_ext {μ ν : Measure Pt} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ r t, μ (Iic r ×ˢ Iic t) = ν (Iic r ×ˢ Iic t)) : μ = ν := by
  have h₁ (r : ℝ) : (μ.restrict (Prod.fst ⁻¹' Iic r)).map Prod.snd =
      (ν.restrict (Prod.fst ⁻¹' Iic r)).map Prod.snd := by
    refine Measure.ext_of_Iic _ _ fun t => ?_
    have he : (Prod.snd ⁻¹' Iic t ∩ Prod.fst ⁻¹' Iic r : Set Pt) = Iic r ×ˢ Iic t := by
      ext p; exact and_comm
    rw [Measure.map_apply measurable_snd measurableSet_Iic,
      Measure.map_apply measurable_snd measurableSet_Iic,
      Measure.restrict_apply (measurable_snd measurableSet_Iic),
      Measure.restrict_apply (measurable_snd measurableSet_Iic),he,h]
  apply Measure.ext_prod
  intro S T hS hT
  have h₂ : (μ.restrict (Prod.snd ⁻¹' T)).map Prod.fst =
      (ν.restrict (Prod.snd ⁻¹' T)).map Prod.fst := by
    refine Measure.ext_of_Iic _ _ fun r => ?_
    have hh := congrArg (fun m : Measure ℝ => m T) (h₁ r)
    rw [Measure.map_apply measurable_snd hT,Measure.map_apply measurable_snd hT,
      Measure.restrict_apply (measurable_snd hT),Measure.restrict_apply (measurable_snd hT),
      inter_comm] at hh
    rw [Measure.map_apply measurable_fst measurableSet_Iic,Measure.map_apply measurable_fst measurableSet_Iic,
      Measure.restrict_apply (measurable_fst measurableSet_Iic),
      Measure.restrict_apply (measurable_fst measurableSet_Iic)]
    exact hh
  have hh := congrArg (fun m : Measure ℝ => m S) h₂
  rw [Measure.map_apply measurable_fst hS,Measure.map_apply measurable_fst hS,
    Measure.restrict_apply (measurable_fst hS),Measure.restrict_apply (measurable_fst hS)] at hh
  exact hh

lemma cdf_upper {μ ν : Measure Pt} [IsFiniteMeasure ν]
    (h : ∀ r t, μ (Iio r ×ˢ Iio t) ≤ ν (Iic r ×ˢ Iic t)) (r t : ℝ) :
    μ (Iic r ×ˢ Iic t) ≤ ν (Iic r ×ˢ Iic t) := by
  let d := fun n : ℕ => 1 / (n+1:ℝ)
  have hd (n) : 0 < d n := by unfold d; positivity
  have hl : Tendsto d atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  have ha : Antitone d := by
    intro i j hij
    unfold d
    gcongr
  let V := fun n => Iic (r+d n) ×ˢ Iic (t+d n)
  have hv : Antitone V := fun _ _ h' => prod_mono
    (Iic_subset_Iic.mpr (by gcongr; exact ha h')) (Iic_subset_Iic.mpr (by gcongr; exact ha h'))
  have he : ⋂ n, V n = Iic r ×ˢ Iic t := by
    ext p
    rw [mem_iInter]
    constructor
    · intro hp
      have h₁ := (tendsto_const_nhds (x := r)).add hl
      have h₂ := (tendsto_const_nhds (x := t)).add hl
      rw [add_zero] at h₁ h₂
      exact ⟨ge_of_tendsto h₁ (Eventually.of_forall fun n => (hp n).1),
        ge_of_tendsto h₂ (Eventually.of_forall fun n => (hp n).2)⟩
    · intro hp n
      exact ⟨hp.1.trans (le_add_of_nonneg_right (hd n).le),hp.2.trans (le_add_of_nonneg_right (hd n).le)⟩
  have ht := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => (measurableSet_Iic.prod measurableSet_Iic).nullMeasurableSet) hv ⟨0,measure_ne_top _ _⟩
  rw [he] at ht
  apply ge_of_tendsto ht
  filter_upwards with n
  exact (measure_mono (prod_mono (Iic_subset_Iio.mpr (lt_add_of_pos_right _ (hd n)))
    (Iic_subset_Iio.mpr (lt_add_of_pos_right _ (hd n))))).trans (h _ _)

end
end BLBC.Sweep
