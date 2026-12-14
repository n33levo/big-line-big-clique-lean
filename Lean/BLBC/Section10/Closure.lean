import BLBC.Section10.Integrate
import BLBC.Section10.Convergence

/-!
# One projective field on the entire square by pointwise closure
-/
namespace BLBC.Sweep.Fields
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Layers Second ProbabilityTheory

variable {ξ : Measure ℝ} {f w : Pt → Pt} {x y u v a b c d r M : ℝ}

theorem smoothed_projective [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) (n : ℕ) :
    ∃ M, ∀ x, Ready f w x → ∀ y ∈ inner n, smooth w n x y = asField M (x,y) := by
  let S := {x | Ready f w x}
  have hs : ∀ᵐ x ∂ξ, x ∈ S := ready_ae hw hc
  obtain ⟨v,hv⟩ := hs.exists
  obtain ⟨u,hu,hne⟩ := (hs.and (other v)).exists
  have hr := smooth_respects f w n
  obtain ⟨P,Q,R,T,h⟩ := hr.shape hu hv hne
  exact projective_on_inner h (coefficient_identities hr (typical_infinite hs) hu hv hne h)

def evaluations (s : Set Pt) : Mat →ₗ[ℝ] (↥s → Pt) where
  toFun M z := asField M z.val
  map_add' M N := by funext z; simp
  map_smul' r M := by funext z; simp

lemma closed_fields (s : Set Pt) (A : ℕ → Mat)
    (h : ∀ z ∈ s, Tendsto (fun n => asField (A n) z) atTop (𝓝 (w z))) :
    ∃ M, ∀ z ∈ s, w z = asField M z := by
  let W := LinearMap.range (evaluations s)
  have ht : Tendsto (fun n => evaluations s (A n)) atTop (𝓝 (fun z : ↥s => w z.val)) :=
    tendsto_pi_nhds.mpr (fun z => h z.val z.property)
  have he := W.isClosed_of_finiteDimensional.mem_of_tendsto ht
    (Eventually.of_forall fun n => show evaluations s (A n) ∈ W from ⟨A n,rfl⟩)
  obtain ⟨M,hM⟩ := he
  exact ⟨M,fun z hz => (congrFun hM ⟨z,hz⟩).symm⟩

theorem global_field [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) :
    ∃ M, ∀ᵐ z ∂ξ.prod unitVolume, w z = asField M z := by
  choose A hA using smoothed_projective hw hc
  let S := {z : Pt | Ready f w z.1 ∧ z.2 ∈ Ioo (0:ℝ) 1 ∧
    Tendsto (fun n => smooth w n z.1 z.2) atTop (𝓝 (w z))}
  have ht (z : Pt) (hz : z ∈ S) : Tendsto (fun n => asField (A n) z) atTop (𝓝 (w z)) := by
    apply hz.2.2.congr'
    filter_upwards [eventually_inner hz.2.1] with n hn
    exact hA n z.1 hz.1 z.2 hn
  obtain ⟨M,hM⟩ := closed_fields S A ht
  refine ⟨M,(Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hw (field_cont M).measurable)).mpr ?_⟩
  filter_upwards [ready_ae hw hc] with x hx
  have hunit : ∀ᵐ y ∂unitVolume, y ∈ Ioo (0:ℝ) 1 := by
    rw [unitVolume,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hunit,hx.converges] with y hy h
  exact hM (x,y) ⟨hx,hy,h⟩

end
end BLBC.Sweep.Fields

