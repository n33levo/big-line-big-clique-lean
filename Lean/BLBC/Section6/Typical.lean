import BLBC.Section6.Directions

/-!
# Two-sided recurrence of directions at typical ranks

For each fixed rational lower endpoint, at most one point of the support
can have a null interval on its left. The same proof works on the right.
Apply this observation on inverse images of a countable topological basis.
-/
namespace BLBC.Sweep
open MeasureTheory Filter Set Topology
noncomputable section

lemma left_nearby (μ : Measure ℝ) [NullSingletonClass μ] (a : ℝ) :
    ∀ᵐ x ∂μ, a < x → 0 < μ (Ioo a x) := by
  let S := {x | x ∈ μ.support ∧ a < x ∧ μ (Ioo a x) = 0}
  have h (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) : ¬ x < y := fun hxy =>
    ((Measure.mem_support_iff_forall x).mp hx.1 _ (Ioo_mem_nhds hx.2.1 hxy)).ne' hy.2.2
  have hs : S.Subsingleton := fun x hx y hy => le_antisymm
    (le_of_not_gt (h y x hy hx)) (le_of_not_gt (h x y hx hy))
  filter_upwards [Measure.support_mem_ae (μ := μ),hs.countable.ae_notMem μ] with x hx hS hax
  exact pos_of_ne_zero fun hz => hS ⟨hx,hax,hz⟩

lemma right_nearby (μ : Measure ℝ) [NullSingletonClass μ] (b : ℝ) :
    ∀ᵐ x ∂μ, x < b → 0 < μ (Ioo x b) := by
  let S := {x | x ∈ μ.support ∧ x < b ∧ μ (Ioo x b) = 0}
  have h (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) : ¬ x < y := fun hxy =>
    ((Measure.mem_support_iff_forall y).mp hy.1 _ (Ioo_mem_nhds hxy hy.2.1)).ne' hx.2.2
  have hs : S.Subsingleton := fun x hx y hy => le_antisymm
    (le_of_not_gt (h y x hy hx)) (le_of_not_gt (h x y hx hy))
  filter_upwards [Measure.support_mem_ae (μ := μ),hs.countable.ae_notMem μ] with x hx hS hxb
  exact pos_of_ne_zero fun hz => hS ⟨hx,hxb,hz⟩

lemma nearby (μ : Measure ℝ) [NullSingletonClass μ] :
    ∀ᵐ x ∂μ, (∀ a, a < x → 0 < μ (Ioo a x)) ∧ (∀ b, x < b → 0 < μ (Ioo x b)) := by
  have hl : ∀ᵐ (x : ℝ) ∂μ, ∀ a : ℚ, (a:ℝ) < x → 0 < μ (Ioo (a:ℝ) x) :=
    ae_all_iff.mpr fun (a : ℚ) => left_nearby μ a
  have hr : ∀ᵐ (x : ℝ) ∂μ, ∀ b : ℚ, x < (b:ℝ) → 0 < μ (Ioo x (b:ℝ)) :=
    ae_all_iff.mpr fun (b : ℚ) => right_nearby μ b
  filter_upwards [hl,hr] with x hx hy
  constructor
  · intro a ha
    obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn ha
    exact (hx q h₂).trans_le (measure_mono (Ioo_subset_Ioo_left h₁.le))
  · intro b hb
    obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hb
    exact (hy q h₁).trans_le (measure_mono (Ioo_subset_Ioo_right h₂.le))

def TwoSided (μ : Measure ℝ) (g : ℝ → Pt) (x : ℝ) : Prop :=
  ∀ U ∈ 𝓝 (g x), (∀ a, a < x → 0 < μ (Ioo a x ∩ g ⁻¹' U)) ∧
    (∀ b, x < b → 0 < μ (Ioo x b ∩ g ⁻¹' U))

theorem two_sided_ae (μ : Measure ℝ) [NullSingletonClass μ] {g : ℝ → Pt} (hg : Measurable g) :
    ∀ᵐ x ∂μ, TwoSided μ g x := by
  obtain ⟨B,hc,_,hb⟩ := TopologicalSpace.exists_countable_basis Pt
  have h : ∀ᵐ x ∂μ, ∀ V ∈ B, g x ∈ V →
      (∀ a, a < x → 0 < μ.restrict (g ⁻¹' V) (Ioo a x)) ∧
      (∀ b, x < b → 0 < μ.restrict (g ⁻¹' V) (Ioo x b)) := by
    apply (ae_ball_iff hc).mpr
    intro V hv
    exact (ae_restrict_iff' (hg (hb.isOpen hv).measurableSet)).mp (nearby _)
  filter_upwards [h] with x hx U hu
  obtain ⟨V,hv,hxv,hvu⟩ := hb.mem_nhds_iff.mp hu
  obtain ⟨hl,hr⟩ := hx V hv hxv
  simp only [Measure.restrict_apply measurableSet_Ioo] at hl hr
  exact ⟨fun a ha => (hl a ha).trans_le
    (measure_mono (inter_subset_inter_right _ (preimage_mono hvu))),
    fun b hb' => (hr b hb').trans_le
    (measure_mono (inter_subset_inter_right _ (preimage_mono hvu)))⟩

def Typical (P : Measure Pt) (x : ℝ) : Prop :=
  TwoSided (rho P) (direction P) x ∧ direction P x ≠ 0 ∧
    ∀ᵐ y ∂rho P, (x < y → 0 ≤ det2 (direction P x) (direction P y)) ∧
      (y < x → 0 ≤ det2 (direction P y) (direction P x))

variable {P : Measure Pt} [IsFiniteMeasure P]

theorem typical_ae [NullSingletonClass (rho P)] (hr : Rectangles P)
    (ho : ∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1) :
    ∀ᵐ x ∂rho P, Typical P x := by
  have h := detField_nonneg hr ho
  have h' := Measure.measurePreserving_swap.quasiMeasurePreserving.ae h
  exact (two_sided_ae _ (direction_meas P)).and ((direction_ne_zero P).and
    (Measure.ae_ae_of_ae_prod (h.and h')))

lemma pair_ac (hr : Rectangles P) (ho : ∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1) :
    P ≪ (rho P).prod (rho P) := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hs hz
  apply (measureReal_eq_zero_iff (measure_ne_top P S)).mp
  rw [← pair_density hr ho hs,
    Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_left hz),integral_zero_measure]

lemma typical_pairs [NullSingletonClass (rho P)] (hr : Rectangles P)
    (ho : ∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1) :
    ∀ᵐ p ∂P, Typical P p.1 ∧ Typical P p.2 ∧ 0 < det2 (direction P p.1) (direction P p.2) := by
  have h := typical_ae hr ho
  have hac := (pair_ac hr ho).ae_le
  have h₁ : ∀ᵐ p ∂P, Typical P p.1 := hac (Measure.quasiMeasurePreserving_fst.ae h)
  have h₂ : ∀ᵐ p ∂P, Typical P p.2 := hac (Measure.quasiMeasurePreserving_snd.ae h)
  exact h₁.and (h₂.and (detField_pos hr ho))

end
end BLBC.Sweep
