import Paper.Projection

/-! The orthogonal test gives membership for almost every slope. Work
on a countable dense subset of the parameter strip to obtain common
representatives. Continuity extends the resulting L² function. -/
namespace BLBC.Sweep.Fields.Paper
open Classical MeasureTheory Filter Topology Set Metric Second Manuscript
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 430000
set_option synthInstance.maxSize 3200
variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {f w : Pt → Pt} {n : ℕ} {a c : ℝ}


def strip (n : ℕ) := inner n ×ˢ slopes n

lemma extend_parameters {S : Set Pt}
    (h : ∀ a ∈ inner n, ∀ᵐ c ∂(volume : Measure ℝ), c ∈ slopes n → (a,c) ∈ S) :
    strip n ⊆ closure S := by
  rintro ⟨a,c⟩ ⟨ha,hc⟩
  apply _root_.mem_closure_iff.mpr
  intro V hv hp
  let U := (fun t => (a,t)) ⁻¹' V ∩ slopes n
  have hu : IsOpen U := (hv.preimage (continuous_const.prodMk continuous_id)).inter isOpen_Ioo
  obtain ⟨d,he,⟨hv',hd⟩⟩ := (Measure.dense_of_ae (h a ha)).exists_mem_open hu
    (show U.Nonempty from ⟨c,hp,hc⟩)
  exact ⟨(a,d),hv',he hd⟩

omit [NullSingletonClass ξ] [IsProbabilityMeasure ξ] in
lemma full_set {R : Set ℝ} (T : ℝ → Pt → ℝ) (hR : ∀ᵐ x ∂ξ, x ∈ R)
    (hc : ∀ t ∈ R, Continuous (T t))
    (ht : strip n ⊆ closure {z : Pt | ∃ p, ∀ᵐ x ∂ξ, T x z = line p x}) :
    ∃ S : Set ℝ, (∀ᵐ x ∂ξ, x ∈ S) ∧ S ⊆ R ∧
      ∀ u ∈ S, ∀ v ∈ S, ∀ x ∈ S, ∀ z ∈ strip n,
        (v-u)*T x z = (v-x)*T u z + (x-u)*T v z := by
  let Z := {z : Pt | ∃ p, ∀ᵐ x ∂ξ, T x z = line p x}
  have hd : strip n ⊆ closure Z := ht
  obtain ⟨D,hD,hsub,hcl⟩ := TopologicalSpace.exists_countable_dense_subset Z
  have hd' : strip n ⊆ closure D := hd.trans (closure_minimal hcl isClosed_closure)
  have h (z : Pt) (hz : z ∈ D) : ∃ p, ∀ᵐ x ∂ξ, T x z = line p x := hsub hz
  choose! p hp using h
  let S := {x | x ∈ R ∧ ∀ z ∈ D, T x z = line (p z) x}
  have hS : ∀ᵐ x ∂ξ, x ∈ S := by
    filter_upwards [hR,(ae_ball_iff hD (p := fun x z _ => T x z = line (p z) x)).mpr hp] with x hx hh
    exact ⟨hx,hh⟩
  refine ⟨S,hS,fun _ hx => hx.1,?_⟩
  intro u hu v hv x hx z hz
  let L := fun z => (v-u)*T x z
  let R := fun z => (v-x)*T u z + (x-u)*T v z
  have he : EqOn L R D := by
    intro z hz
    unfold L R
    rw [hx.2 z hz,hu.2 z hz,hv.2 z hz]
    unfold line
    ring
  have hl : Continuous L := continuous_const.mul (hc x hx.1)
  have hr : Continuous R := (continuous_const.mul (hc u hu.1)).add (continuous_const.mul (hc v hv.1))
  exact he.closure hl hr (hd' hz)


end
end BLBC.Sweep.Fields.Paper
