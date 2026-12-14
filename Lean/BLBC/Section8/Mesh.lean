import BLBC.Section8.Stairs

/-!
# Upper approximations by mesh tests

The spatial support of the approximation is in a fixed compact
set, independent of the tolerance. Upper bounds for a test and
its negative then suffice.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


lemma stairs_eq (d : ℕ) (S : Finset Grid) (f : Grid → C(Details,ℝ)) (z : Marked) :
    stairs d S f z =
      if cellIndex d z.1 ∈ S then f (cellIndex d z.1) z.2 else 0 := by
  unfold stairs
  by_cases h : cellIndex d z.1 ∈ S
  · rw [ite_eq_left h,Finset.sum_eq_single_of_mem _ h]
    · exact Set.indicator_of_mem (patch_iff.mpr rfl) _
    · intro g _ hg
      exact Set.indicator_of_notMem (mt patch_iff.mp (Ne.symm hg)) _
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun g hg => Set.indicator_of_notMem
      (fun hz => h ((patch_iff.mp hz).symm ▸ hg)) _

variable {F : Marked → ℝ} {R ε : ℝ}

theorem upper_mesh (hf : Continuous F) (hs : HasCompactSupport F)
    (hR : ∀ z, R < ‖z.1‖ → F z = 0) (he : 0 < ε) :
    ∃ (d : ℕ) (S : Finset Grid) (f : Grid → C(Details,ℝ)), F ≤ stairs d S f ∧
      stairs d S f ≤ fun z => F z + (spatial (R+2)).indicator (fun _ => 2*ε) z := by
  let _ := TopologicalSpace.metrizableSpaceMetric Details
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp (hs.uniformContinuous_of_continuous hf) ε he
  have ht : Tendsto (fun d => (denom d:ℝ)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto denom atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
    exact (tendsto_natCast_atTop_atTop.comp h).inv_tendsto_atTop
  obtain ⟨d,h⟩ := (ht.eventually_lt_const hδ).exists
  let S := (box ((denom d:ℝ)*R)).filter fun g => ‖node d g‖ ≤ R+1
  let f : Grid → C(Details,ℝ) := fun g => ⟨fun t => F (node d g,t) + ε,by fun_prop⟩
  have hm (z : Marked) : ‖z.1‖ ≤ R → cellIndex d z.1 ∈ S := by
    intro hz
    apply Finset.mem_filter.mpr
    refine ⟨grid_mem ?_,?_⟩
    · rw [norm_smul,Real.norm_natCast]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
    · have hu := norm_sub_norm_le (node d (cellIndex d z.1)) z.1
      rw [← dist_eq_norm,dist_comm] at hu
      linarith [mesh_dist d z.1]
  have hb (z : Marked) : F z ≤ stairs d S f z ∧
      stairs d S f z ≤ F z + (spatial (R+2)).indicator (fun _ => 2*ε) z := by
    rw [stairs_eq]
    split
    · rename_i hz
      have ho : z ∈ spatial (R+2) := by
        have hu := norm_sub_norm_le z.1 (node d (cellIndex d z.1))
        rw [← dist_eq_norm] at hu
        change ‖z.1‖ ≤ R+2
        linarith [mesh_dist d z.1,(Finset.mem_filter.mp hz).2]
      have he' : dist z (node d (cellIndex d z.1),z.2) < δ := by
        rw [Prod.dist_eq]
        exact max_lt ((near_node d z.1).trans_lt h) (by simpa using hδ)
      have hg := hd he'
      rw [Real.dist_eq,abs_lt] at hg
      rw [Set.indicator_of_mem ho]
      change F z ≤ F _ + ε ∧ F _ + ε ≤ F z + 2*ε
      constructor <;> linarith
    · rename_i hz
      rw [hR z (lt_of_not_ge (mt (hm z) hz)),zero_add]
      exact ⟨le_rfl,Set.indicator_nonneg (fun _ _ => by positivity) _⟩
  exact ⟨d,S,f,fun z => (hb z).1,fun z => (hb z).2⟩

end
end BLBC.Sweep.Local

