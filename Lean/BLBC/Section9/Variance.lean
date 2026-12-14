import BLBC.Section9.Original

/-!
# Testing both moments of the same measurable set
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

open ProbabilityTheory

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {Q : Set Pt} {π : ProbabilityMeasure Process}

def momentOne (g : Pt → ℝ≥0∞) (S : Set Pt) : PairTest := fun z =>
  g z.1 * (S ×ˢ (Set.univ : Set Pt)).indicator 1 z.2
def momentTwo (S : Set Pt) : PairTest := fun z => (S ×ˢ S).indicator 1 z.2

lemma one_meas {g : Pt → ℝ≥0∞} (hg : Measurable g) {S : Set Pt} (hs : MeasurableSet S) :
    Measurable (momentOne g S) :=
  (hg.comp measurable_fst).mul ((measurable_const.indicator (hs.prod MeasurableSet.univ)).comp
    measurable_snd)

lemma two_meas {S : Set Pt} (hs : MeasurableSet S) : Measurable (momentTwo S) :=
  (measurable_const.indicator (hs.prod hs)).comp measurable_snd

lemma iid_one (g : Pt → ℝ≥0∞) {S : Set Pt} (hs : MeasurableSet S) (q : Pt)
    (m : Measure Pt) [IsProbabilityMeasure m] :
    iid (momentOne g S) q m = g q * m S := by
  simp only [iid,momentOne]
  rw [lintegral_const_mul (f := (S ×ˢ (Set.univ : Set Pt)).indicator 1) _ (measurable_const.indicator (hs.prod MeasurableSet.univ)),
    lintegral_indicator_one (hs.prod MeasurableSet.univ),Measure.prod_prod,measure_univ,mul_one]

lemma iid_two {S : Set Pt} (hs : MeasurableSet S) (q : Pt)
    (m : Measure Pt) [IsProbabilityMeasure m] :
    iid (momentTwo S) q m = m S * m S := by
  unfold iid momentTwo
  rw [lintegral_indicator_one (hs.prod hs),Measure.prod_prod]

lemma am_gm {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) :
    x*y+x*y ≤ x*x+y*y ∧ (x*y+x*y = x*x+y*y → x = y) := by
  have h := ENNReal.mul_ne_top hx hy
  have hx' := ENNReal.mul_ne_top hx hx
  have hy' := ENNReal.mul_ne_top hy hy
  constructor
  · rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨h,h⟩)
      (ENNReal.add_ne_top.mpr ⟨hx',hy'⟩),ENNReal.toReal_add h h,ENNReal.toReal_add hx' hy']
    simp only [ENNReal.toReal_mul]
    nlinarith [sq_nonneg (x.toReal-y.toReal)]
  intro he
  have ht := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add h h,ENNReal.toReal_add hx' hy'] at ht
  simp only [ENNReal.toReal_mul] at ht
  have e : x.toReal = y.toReal := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  rw [← ENNReal.ofReal_toReal hx,← ENNReal.ofReal_toReal hy,e]

lemma zero_variance {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u v g : Ω → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) (hg : Measurable g)
    (hb : ∀ ω, g ω ≤ 1) (h₁ : (∫⁻ ω, u ω ∂μ) = ∫⁻ ω, g ω * g ω ∂μ)
    (h₂ : (∫⁻ ω, v ω ∂μ) = ∫⁻ ω, g ω * g ω ∂μ)
    (he : ∀ᵐ ω ∂μ, ∃ y, y ≠ ∞ ∧ u ω = g ω * y ∧ v ω = y*y) :
    ∀ᵐ ω ∂μ, ∀ y, y ≠ ∞ → u ω = g ω * y → v ω = y*y → g ω = y := by
  have hfin : (∫⁻ ω, g ω * g ω ∂μ) ≠ ∞ := ne_of_lt
    ((lintegral_le_const (ae_of_all μ (fun ω => mul_le_mul' (hb ω) (hb ω)))).trans_lt (by simp))
  have hf (ω : Ω) : g ω ≠ ∞ := ne_of_lt ((hb ω).trans_lt ENNReal.one_lt_top)
  have hle : (fun ω => u ω + u ω) ≤ᵐ[μ] (fun ω => g ω * g ω + v ω) := by
    filter_upwards [he] with ω h
    obtain ⟨y,hy,e,f⟩ := h
    rw [e,f]
    exact (am_gm (hf ω) hy).1
  have h := ae_eq_of_ae_le_of_lintegral_le hle
    (by rw [lintegral_add_left hu,h₁]; exact ENNReal.add_ne_top.mpr ⟨hfin,hfin⟩)
    (((hg.mul hg).add hv).aemeasurable)
    (by rw [lintegral_add_left (f := fun ω => g ω * g ω) (hg.mul hg),lintegral_add_left hu,h₁,h₂])
  filter_upwards [h] with ω hω
  intro y hy e f
  apply (am_gm (hf ω) hy).2
  rwa [← e,← f]

end
end BLBC.Sweep.Layers

