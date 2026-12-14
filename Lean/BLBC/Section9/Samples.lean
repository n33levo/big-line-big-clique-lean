import BLBC.Section9.Placement
import Mathlib.Topology.UrysohnsLemma

/-!
# The same normalized distribution of marks in both spatial regions
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

variable {ω : Process} {φ : ℕ → ℕ} {ν : Measure Details} [IsFiniteMeasure ν]

lemma support_bump {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {V : Set X} (ho : IsOpen V) {x : X} (hx : x ∈ V) (hs : x ∈ μ.support) :
    ∃ f : C(X,ℝ), HasCompactSupport (⇑f) ∧ tsupport (⇑f) ⊆ V ∧ 0 < ∫ y, f y ∂μ := by
  obtain ⟨f,he,hc,hv,hf⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    isCompact_singleton ho (Set.singleton_subset_iff.mpr hx)
  refine ⟨f,hc,hv,?_⟩
  apply (integral_pos_iff_support_of_nonneg (fun y => (hf y).1)
    (f.continuous.integrable_of_hasCompactSupport hc)).mpr
  apply (Measure.mem_support_iff_forall x).mp hs
  exact f.continuous.continuousAt.eventually_ne
    (show f x ≠ 0 by rw [he (mem_singleton x)]; exact one_ne_zero)

lemma spatial_bump {E : Set Pt} (ho : IsOpen E) (hne : E.Nonempty) :
    ∃ f : C(Pt,ℝ), HasCompactSupport (⇑f) ∧ tsupport (⇑f) ⊆ E ∧ 0 < ∫ y, f y := by
  obtain ⟨x,hx⟩ := hne
  exact support_bump ho hx (by rw [Measure.support_eq_univ]; exact mem_univ _)

def productTest (f : C(Pt,ℝ)) (g : C(Details,ℝ)) (z : Marked) := f z.1 * g z.2

lemma productTest_cont (f : C(Pt,ℝ)) (g : C(Details,ℝ)) : Continuous (productTest f g) :=
  (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)

lemma productTest_compact {f : C(Pt,ℝ)} (hf : HasCompactSupport (⇑f)) (g : C(Details,ℝ)) :
    HasCompactSupport (productTest f g) := by
  have hc := IsCompact.prod (show IsCompact (tsupport (⇑f)) from hf)
    (isCompact_univ (X := Details))
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hc.isClosed
  intro z hz
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),mem_univ _⟩

lemma sample_limit (ha : OnPlane ω φ ν) {f : C(Pt,ℝ)} (hf : HasCompactSupport (⇑f))
    (g : C(Details,ℝ)) :
    Tendsto (fun k => ∫ z, productTest f g z ∂scaled ω (φ k).factorial)
      atTop (𝓝 ((∫ x, f x) * ∫ d, g d ∂ν)) := by
  rw [← integral_prod_mul]
  exact ha _ (productTest_cont f g) (productTest_compact hf g)

theorem layer_distributions (ha : OnPlane ω φ ν) {E : Bool → Set Pt}
    (ho : ∀ b, IsOpen (E b)) (hne : ∀ b, (E b).Nonempty) :
    ∃ f : Bool → C(Pt,ℝ), (∀ b, tsupport (⇑(f b)) ⊆ E b ∧ 0 < ∫ x, f b x) ∧
      ∀ b (g : C(Details,ℝ)),
        Tendsto (fun k => (∫ z, productTest (f b) g z ∂scaled ω (φ k).factorial) /
          (∫ x, f b x)) atTop (𝓝 (∫ d, g d ∂ν)) := by
  choose f hf hs hp using fun b => spatial_bump (ho b) (hne b)
  refine ⟨f,fun b => ⟨hs b,hp b⟩,fun b g => ?_⟩
  have ht := (sample_limit ha (hf b) g).div_const (∫ x, f b x)
  rwa [mul_div_cancel_left₀ _ (hp b).ne'] at ht

end
end BLBC.Sweep.Layers

