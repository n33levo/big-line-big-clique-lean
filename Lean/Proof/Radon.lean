import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.UrysohnsLemma

namespace BLBC.Sweep.Local.Radons
open Classical MeasureTheory Filter Topology Set Metric TopologicalSpace
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
local notation "Tests" => CompactlySupportedContinuousMap X ℝ

/-! Page 19, the facts on vague topology. Realize locally finite
measures by all their compactly supported continuous test integrals. -/

structure Space (X : Type) [TopologicalSpace X] [MeasurableSpace X] where
  μ : Measure X
  finite : IsLocallyFiniteMeasure μ

attribute [instance] Space.finite

def action (m : Space X) := CompactlySupportedContinuousMap.integralPositiveLinearMap m.μ
def eval (m : Space X) : Tests → ℝ := fun f => action m f
instance : TopologicalSpace (Space X) := TopologicalSpace.induced eval inferInstance

theorem eval_injective : Function.Injective (eval (X := X)) := by
  rintro ⟨μ,hμ⟩ ⟨ν,hν⟩ h
  have he : μ = ν := Measure.ext_of_integral_eq_on_compactlySupported fun f => congrFun h f
  cases he
  rfl

theorem eval_embedding : IsEmbedding (eval (X := X)) := IsEmbedding.induced eval_injective

theorem eval_closed : IsClosed (Set.range (eval (X := X))) := by
  apply isClosed_of_closure_subset
  intro v hv
  have add (f g : Tests) : v (f+g) = v f + v g := by
    apply closure_minimal (s := Set.range eval)
      (t := {w : Tests → ℝ | w (f+g) = w f + w g}) ?_
      (isClosed_eq (continuous_apply _) ((continuous_apply _).add (continuous_apply _))) hv
    rintro _ ⟨m,rfl⟩
    exact map_add (action m) _ _
  have smul (r : ℝ) (f : Tests) : v (r • f) = r • v f := by
    apply closure_minimal (s := Set.range eval)
      (t := {w : Tests → ℝ | w (r • f) = r • w f}) ?_
      (isClosed_eq (continuous_apply _) (show Continuous (fun w : Tests → ℝ => r • w f) by fun_prop)) hv
    rintro _ ⟨m,rfl⟩
    exact map_smul (action m) _ _
  have pos (f : Tests) (hf : 0 ≤ f) : 0 ≤ v f := by
    apply closure_minimal (s := Set.range eval)
      (t := {w : Tests → ℝ | 0 ≤ w f}) ?_
      (isClosed_le continuous_const (continuous_apply _)) hv
    rintro _ ⟨m,rfl⟩
    exact (action m).map_nonneg hf
  let L : Tests →ₗ[ℝ] ℝ := ⟨⟨v,add⟩,smul⟩
  let P := PositiveLinearMap.mk₀ L pos
  refine ⟨⟨RealRMK.rieszMeasure P,inferInstance⟩,?_⟩
  ext f
  exact RealRMK.integral_rieszMeasure P f

theorem eval_compact (s : Set (Space X))
    (hb : ∀ f : Tests, ∃ B : ℝ, ∀ m ∈ s, |eval m f| ≤ B) : IsCompact (closure s) := by
  choose b h using hb
  apply eval_embedding.isCompact_iff.mpr
  have emb : IsClosedEmbedding (eval (X := X)) := ⟨eval_embedding,eval_closed⟩
  rw [← emb.isClosedMap.closure_image_eq_of_continuous emb.continuous]
  apply (isCompact_Icc (a := -b) (b := b)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  rintro _ ⟨m,hm,rfl⟩
  exact ⟨fun f => (abs_le.mp (h f m hm)).1,fun f => (abs_le.mp (h f m hm)).2⟩

omit [T2Space X] in
lemma abs_action (m : Space X) (f g : Tests) (c : ℝ)
    (h : ∀ x, |f x| ≤ c * g x) : |action m f| ≤ c * action m g := by
  have hu : f ≤ c • g := fun x => (abs_le.mp (h x)).2
  have hl : -(c • g) ≤ f := fun x => (abs_le.mp (h x)).1
  have h₁ : action m (-(c • g)) ≤ action m f := (action m).monotone hl
  have h₂ : action m f ≤ action m (c • g) := (action m).monotone hu
  rw [map_neg,map_smul,smul_eq_mul] at h₁
  rw [map_smul,smul_eq_mul] at h₂
  exact abs_le.mpr ⟨h₁,h₂⟩

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
lemma cutoff (K : Set X) (hc : IsCompact K) :
    ∃ g : Tests, (∀ x ∈ K, g x = 1) ∧ 0 ≤ g := by
  obtain ⟨f,hf,_,hs,hb⟩ := exists_continuous_one_zero_of_isCompact hc isClosed_empty
    (disjoint_empty K)
  exact ⟨⟨f,hs⟩,hf,fun x => (hb x).1⟩

theorem relative_compact (s : Set (Space X))
    (hb : ∀ K : Set X, IsCompact K → ∃ B : ℝ, ∀ m ∈ s, m.μ.real K ≤ B) :
    IsCompact (closure s) := by
  apply eval_compact
  intro f
  let K := tsupport f
  have hK : IsCompact K := f.hasCompactSupport
  obtain ⟨B,hB⟩ := hb K hK
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn f.continuous.continuousOn
  refine ⟨|C| * B,fun m hm => ?_⟩
  change |∫ x, f x ∂m.μ| ≤ _
  have he : (∫ x in K, f x ∂m.μ) = ∫ x, f x ∂m.μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds)
  rw [← he,← Real.norm_eq_abs]
  let _ : IsFiniteMeasure (m.μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := m.μ)⟩
  refine (norm_integral_le_of_norm_le_const (C := |C|) ?_).trans ?_
  · exact (ae_restrict_mem hK.measurableSet).mono fun x hx => (hC x hx).trans (le_abs_self _)
  simpa using mul_le_mul_of_nonneg_left (hB m hm) (abs_nonneg C)

end
end BLBC.Sweep.Local.Radons
