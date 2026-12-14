import Proof.Mean

/-! Lemma 11.1. The orthogonal projection for the two generators. -/
namespace BLBC.Sweep.Spatial.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset Function
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S T : E →ₗᵢ[ℝ] E} {x : E}
def differences (S T : E →ₗᵢ[ℝ] E) : Submodule ℝ E :=
  LinearMap.range (S.toLinearMap - LinearMap.id) ⊔
    LinearMap.range (T.toLinearMap - LinearMap.id)

lemma fixed_iff (S : E →ₗᵢ[ℝ] E) :
    x ∈ (LinearMap.range (S.toLinearMap - LinearMap.id))ᗮ ↔ S x = x := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hx
    have he := hx (S x - x) ⟨x,rfl⟩
    rw [inner_sub_left,sub_eq_zero] at he
    apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ)
    · exact (S.norm_map x).le
    · rw [he]
      simp
  · rintro hx _ ⟨u,rfl⟩
    change inner ℝ (S u - u) x = 0
    rw [inner_sub_left,← hx,S.inner_map_map,hx,sub_self]

lemma invariant_iff :
    x ∈ (differences S T)ᗮ ↔ S x = x ∧ T x = x := by
  constructor
  · intro h
    exact ⟨(fixed_iff S).mp (Submodule.orthogonal_le le_sup_left h),
      (fixed_iff T).mp (Submodule.orthogonal_le le_sup_right h)⟩
  · rintro ⟨hs,ht⟩
    have h₁ := (Submodule.mem_orthogonal _ _).mp ((fixed_iff S).mpr hs)
    have h₂ := (Submodule.mem_orthogonal _ _).mp ((fixed_iff T).mpr ht)
    rw [differences,Submodule.mem_orthogonal]
    intro y hy
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
    rw [inner_add_left,h₁ _ hu,h₂ _ hv,add_zero]

lemma kill_span (hc : Function.Commute S T)
    (hx : x ∈ (differences S T).topologicalClosure) :
    Tendsto (fun n => rect S T n x) atTop (𝓝 0) := by
  have he : UniformEquicontinuous (rect S T) :=
    LipschitzWith.uniformEquicontinuous _ 1 (rect_lip S T)
  have hclosed : IsClosed {u : E | Tendsto (fun n => rect S T n u) atTop (𝓝 0)} :=
    he.equicontinuous.isClosed_setOfPred_tendsto continuous_const
  refine closure_minimal (s := (differences S T : Set E)) ?_ hclosed hx
  intro u hu
  obtain ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hu
  change Tendsto (fun n => rect S T n (S p - p + (T q - q))) atTop (𝓝 0)
  simp only [rect_add]
  simpa only [add_zero] using (shrink_left hc p).add (shrink_right S T q)

theorem joint_projection [CompleteSpace E] (hc : Function.Commute S T) (x : E) :
    Tendsto (fun n => rect S T n x) atTop (𝓝 ((differences S T)ᗮ.starProjection x)) := by
  let y := (differences S T)ᗮ.starProjection x
  have hy : y ∈ (differences S T)ᗮ :=
    ((differences S T)ᗮ.orthogonalProjectionOnto x).property
  have hz : x-y ∈ (differences S T).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    exact (differences S T)ᗮ.sub_starProjection_mem_orthogonal x
  have h := (kill_span hc hz).add (rect_fixed (invariant_iff.mp hy).1 (invariant_iff.mp hy).2)
  simp only [← rect_add,sub_add_cancel,zero_add] at h
  exact h

end
end BLBC.Sweep.Spatial.AsWritten
