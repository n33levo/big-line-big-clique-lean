import BLBC.Section5.Tests
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.VectorMeasure.Operations

/-!
# The two signed components of the rank derivative

The bracket with a fixed function is integration against a signed measure.
The two coordinate functions therefore give the desired two components.
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {κ : Measure Pt} {f g : ℝ → ℝ}

def UnitTest (f : ℝ → ℝ) : Prop := Measurable f ∧ ∀ x, |f x| ≤ 1

lemma clip_test : UnitTest clip :=
  ⟨clip.continuous.measurable,fun x => (abs_of_nonneg (clip_mem x).1).trans_le (clip_mem x).2⟩

lemma one_test : UnitTest (fun _ => 1) := ⟨measurable_const,by simp⟩

lemma ind_test {S : Set ℝ} (hS : MeasurableSet S) : UnitTest (ind S) :=
  ⟨measurable_const.indicator hS,fun x => by simp [ind,Set.indicator]; split <;> simp⟩

lemma ramp_test (a : ℚ) (n : ℕ) : UnitTest (ramp a n) :=
  ⟨(ramp a n).continuous.measurable,fun x => clip_test.2 (1 - (n:ℝ)*(x-a))⟩

def signed (κ : Measure Pt) (g : ℝ → ℝ) : SignedMeasure ℝ :=
  (κ.withDensityᵥ (fun p => g p.2)).map Prod.fst -
  (κ.withDensityᵥ (fun p => g p.1)).map Prod.snd

def derivative (κ : Measure Pt) : SignedMeasure ℝ × SignedMeasure ℝ :=
  (signed κ clip, -signed κ (fun _ => 1))

def onSet (κ : Measure Pt) (S : Set ℝ) : Pt :=
  ((derivative κ).1 S,(derivative κ).2 S)

/-- The integral of a test against the two weighted marginal differences. -/
def moment (κ : Measure Pt) (f : ℝ → ℝ) : Pt :=
  (bracket κ f clip, bracket κ (fun _ => 1) f)

lemma bracket_flip (κ : Measure Pt) (f g : ℝ → ℝ) :
    bracket κ g f = -bracket κ f g := by
  rw [bracket,bracket,← integral_neg]
  apply integral_congr_ae
  filter_upwards with p
  unfold wedge
  ring

variable [IsFiniteMeasure κ]

lemma UnitTest.integrable (hg : UnitTest g) {v : Pt → ℝ} (hv : Measurable v) :
    Integrable (fun p => g (v p)) κ :=
  Integrable.of_bound (hg.1.comp hv).aestronglyMeasurable 1
    (Eventually.of_forall fun p => hg.2 (v p))

lemma signed_apply (hg : UnitTest g) {S : Set ℝ} (hS : MeasurableSet S) :
    signed κ g S = bracket κ (ind S) g := by
  have h₁ : Integrable (fun p : Pt => g p.2) κ := hg.integrable measurable_snd
  have h₂ : Integrable (fun p : Pt => g p.1) κ := hg.integrable measurable_fst
  rw [signed,sub_apply,VectorMeasure.map_apply _ measurable_fst hS,
    VectorMeasure.map_apply _ measurable_snd hS,withDensityᵥ_apply h₁ (measurable_fst hS),
    withDensityᵥ_apply h₂ (measurable_snd hS),← integral_indicator (measurable_fst hS),
    ← integral_indicator (measurable_snd hS),← integral_sub (h₁.indicator (measurable_fst hS))
      (h₂.indicator (measurable_snd hS)),bracket]
  apply integral_congr_ae
  filter_upwards with p
  by_cases h : p.1 ∈ S <;> by_cases h' : p.2 ∈ S <;> simp [h,h',ind,wedge,Set.indicator]

lemma onSet_eq {S : Set ℝ} (hS : MeasurableSet S) : onSet κ S = moment κ (ind S) := by
  simp only [onSet,derivative,neg_apply,signed_apply clip_test hS,
    signed_apply one_test hS,moment]
  rw [bracket_flip κ (ind S) (fun _ => 1)]

lemma bracket_ramp_limit (κ : Measure Pt) [IsFiniteMeasure κ] (a : ℚ) (hg : UnitTest g) :
    Tendsto (fun n => bracket κ (ramp a n) g) atTop (𝓝 (bracket κ (ind (Set.Iic a)) g)) := by
  unfold bracket
  apply tendsto_integral_of_dominated_convergence (fun _ => 2)
  · intro n
    have h := (ramp_test a n).1
    exact (((h.comp measurable_fst).mul (hg.1.comp measurable_snd)).sub
      ((h.comp measurable_snd).mul (hg.1.comp measurable_fst))).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards with p
    rw [Real.norm_eq_abs]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add
      (mul_le_mul ((ramp_test a n).2 p.1) (hg.2 _) (abs_nonneg _) zero_le_one)
      (mul_le_mul ((ramp_test a n).2 p.2) (hg.2 _) (abs_nonneg _) zero_le_one)).trans (by norm_num)
  · filter_upwards with p
    exact ((ramp_limit a p.1).mul tendsto_const_nhds).sub
      ((ramp_limit a p.2).mul tendsto_const_nhds)

lemma moment_ramp_limit (κ : Measure Pt) [IsFiniteMeasure κ] (a : ℚ) :
    Tendsto (fun n => moment κ (ramp a n)) atTop (𝓝 (moment κ (ind (Set.Iic a)))) := by
  unfold moment
  refine (bracket_ramp_limit κ a clip_test).prodMk_nhds ?_
  simp_rw [bracket_flip κ _ (fun _ => 1)]
  exact (bracket_ramp_limit κ a one_test).neg

lemma bracket_ind {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    bracket κ (ind A) (ind B) = κ.real (A ×ˢ B) - κ.real (B ×ˢ A) := by
  have h (S : Set Pt) (hs : MeasurableSet S) : Integrable (S.indicator (1 : Pt → ℝ)) κ :=
    (integrable_const (1:ℝ)).indicator hs
  rw [bracket,← integral_indicator_one (hA.prod hB),← integral_indicator_one (hB.prod hA),
    ← integral_sub (h _ (hA.prod hB)) (h _ (hB.prod hA))]
  apply integral_congr_ae
  filter_upwards with p
  simp only [wedge,ind,Set.indicator,Set.mem_prod,Pi.one_apply]
  split_ifs <;> simp_all

end
end BLBC.Sweep
