import BLBC.Section5.Domination

/-!
# Projection inequalities conditional on spatial position
-/
namespace BLBC.Sweep
open MeasureTheory Filter
open scoped NNReal ENNReal
noncomputable section

abbrev Triple := ℝ × ℝ × ℝ

def outerRanks (p : Triple) : Pt := (p.1,p.2.2)
def leftRanks (p : Triple) : Pt := (p.1,p.2.1)
def rightRanks (p : Triple) : Pt := (p.2.1,p.2.2)

lemma outer_meas : Measurable outerRanks := by unfold outerRanks; fun_prop
lemma left_meas : Measurable leftRanks := by unfold leftRanks; fun_prop
lemma right_meas : Measurable rightRanks := by unfold rightRanks; fun_prop

def TripleOrder (p : Triple) : Prop := 0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < 1

lemma tripleOrder_meas : MeasurableSet {p | TripleOrder p} := by
  unfold TripleOrder
  simp only [Set.ofPred_and]
  repeat' first | apply MeasurableSet.inter | apply measurableSet_lt <;> fun_prop

lemma Splits.full {Y : Type} [MeasurableSpace Y] {ρ : Measure (Pt × Y)} {κ : Pt → Measure Y}
    (hκ : Splits ρ κ) {p : Y → Prop} (hp : MeasurableSet {y | p y})
    (h : ∀ᵐ z ∂ρ, p z.2) : ∀ᵐ q ∂area, ∀ᵐ y ∂κ q, p y := by
  let S := {y | p y}ᶜ
  have hz : ρ (Set.univ ×ˢ S) = 0 := by
    apply measure_mono_null _ (ae_iff.mp h)
    intro z hz
    exact hz.2
  have he := (hκ.2 Set.univ S MeasurableSet.univ hp.compl).trans hz
  rw [Measure.restrict_univ,lintegral_eq_zero_iff (hκ.1 _ hp.compl)] at he
  exact he.mono fun _ hq => ae_iff.mpr hq

/-- All measure inequalities in the manuscript's conditional law hold
simultaneously, including the hidden pair lower bound. -/
theorem conditional_projections {μ : FiniteMeasure PairMark} {τ : FiniteMeasure TripleMark}
    {B L : ℕ} (hr : (μ.map ranks : Measure Pt) = volume.restrict triangle)
    (ha : ((μ : Measure PairMark).withDensity gapDensity).map Prod.fst = volume.restrict Ω)
    (hle : (τ.map ends : Measure PairMark) ≤ μ)
    (hlo : (μ : Measure PairMark) ≤ (B:ℝ≥0) • (τ.map ends : Measure PairMark))
    (hadj : ∀ b, (τ.map (adj b) : Measure PairMark) ≤ (L:ℝ≥0) • (μ : Measure PairMark)) :
    ∀ᵐ q ∂area,
      (∀ᵐ p ∂pairAt μ q, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1) ∧
      (∫ p, p.2 - p.1 ∂pairAt μ q) = 1 ∧
      (∀ᵐ p ∂sliceAt τ q, TripleOrder p) ∧
      (sliceAt τ q).map outerRanks ≤ pairAt μ q ∧
      pairAt μ q ≤ (B:ℝ≥0) • (sliceAt τ q).map outerRanks ∧
      (sliceAt τ q).map leftRanks ≤ (L:ℝ≥0) • pairAt μ q ∧
      (sliceAt τ q).map rightRanks ≤ (L:ℝ≥0) • pairAt μ q := by
  have hκ := pairAt_splits (ordered_ae hr) ha
  have hτ := sliceAt_splits (ρ := (τ : Measure TripleMark))
    (spatial_ac hr ha (τ := τ) rfl hle).2.2
  have h₀ : Splits (τ.map ends : Measure PairMark) (fun q => (sliceAt τ q).map outerRanks) := by
    rw [FiniteMeasure.toMeasure_map]
    exact hτ.map outer_meas
  have h₁ : Splits (τ.map (adj true) : Measure PairMark) (fun q => (sliceAt τ q).map leftRanks) := by
    rw [FiniteMeasure.toMeasure_map]
    exact hτ.map left_meas
  have h₂ : Splits (τ.map (adj false) : Measure PairMark) (fun q => (sliceAt τ q).map rightRanks) := by
    rw [FiniteMeasure.toMeasure_map]
    exact hτ.map right_meas
  exact (pairAt_order (ordered_ae hr) ha).and ((pairAt_width (ordered_ae hr) ha).and
    ((hτ.full tripleOrder_meas (strict_ae hr hadj)).and ((h₀.le hκ hle).and
      ((hκ.le (h₀.smul B) hlo).and ((h₁.le (hκ.smul L) (hadj true)).and
        (h₂.le (hκ.smul L) (hadj false)))))))

end
end BLBC.Sweep
