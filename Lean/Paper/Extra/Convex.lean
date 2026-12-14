import BLBC.Section7.Containment
import BLBC.Section7.Area

/-! Page 10. A segment in the zonogon stays in finitely many closed
tiles. Near any point of the segment one can use tiles containing the
point itself. Continuous induction gives the same bound globally. -/
namespace BLBC.Sweep.Paper
open Filter Topology Set Metric
open scoped NNReal
noncomputable section
set_option maxHeartbeats 900000

lemma glue {ι : Type} {S : Set Pt} {F : Pt → ℝ} {K : ℝ}
    (s : Finset ι) (A : ι → Set Pt) (hs : Convex ℝ S) (hk : 0 ≤ K)
    (hc : ∀ i ∈ s, IsClosed (A i)) (hu : ∀ p ∈ S, ∃ i ∈ s, p ∈ A i)
    (hl : ∀ i ∈ s, ∀ x ∈ A i, ∀ y ∈ A i, |F x - F y| ≤ K * dist x y)
    {x y : Pt} (hx : x ∈ S) (hy : y ∈ S) :
    |F x - F y| ≤ K * dist x y := by
  let p : ℝ → Pt := AffineMap.lineMap x y
  have cp : Continuous p := by unfold p; fun_prop
  have hp {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : p t ∈ S := hs.lineMap_mem hx hy ht
  have cf (i) (hi : i ∈ s) : ContinuousOn F (A i) := by
    apply LipschitzOnWith.continuousOn (K := ⟨K,hk⟩)
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [Real.dist_eq]
    exact hl i hi u hu v hv
  have cs : ContinuousOn F S := by
    refine ((locallyFinite_of_finite (fun i : ↥s => A i.val)).continuousOn_iUnion
      (fun i => hc i i.property) (fun i => cf i i.property)).mono ?_
    intro z hz
    obtain ⟨i,hi,h⟩ := hu z hz
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩
  let G := {t : ℝ | |F (p t) - F x| ≤ K * (t * dist x y)}
  have closed : IsClosed (G ∩ Icc (0:ℝ) 1) := by
    rw [inter_comm]
    have h : ContinuousOn (fun t => |F (p t) - F x|) (Icc (0:ℝ) 1) :=
      ((cs.comp cp.continuousOn (fun _ ht => hp ht)).sub continuousOn_const).abs
    exact isClosed_Icc.isClosed_le h (by fun_prop)
  have start : (0:ℝ) ∈ G := by simp [G,p]
  have done : (1:ℝ) ∈ G := by
    refine closed.Icc_subset_of_forall_mem_nhdsWithin start ?_ (right_mem_Icc.mpr zero_le_one)
    rintro t ⟨ht,ht₀,ht₁⟩
    have active : ∀ᶠ u in 𝓝[>] t, ∀ i ∈ s, p u ∈ A i → p t ∈ A i := by
      refine (eventually_all_finset s).mpr fun i hi => ?_
      by_cases h : p t ∈ A i
      · exact .of_forall fun _ _ => h
      have hn := (hc i hi).isOpen_compl.mem_nhds h
      filter_upwards [cp.continuousAt.continuousWithinAt hn] with u hu
      exact fun ha => (hu ha).elim
    filter_upwards [active, Ioc_mem_nhdsGT ht₁] with u ha htu
    obtain ⟨i,hi,hu⟩ := hu _ (hp ⟨ht₀.trans htu.1.le,htu.2⟩)
    have h := hl i hi (p u) hu (p t) (ha i hi hu)
    rw [show dist (p u) (p t) = (u-t) * dist x y by
      rw [show p = ⇑(AffineMap.lineMap x y) from rfl, dist_lineMap_lineMap,
        Real.dist_eq, abs_of_pos (sub_pos.mpr htu.1)]] at h
    change |F (p u) - F x| ≤ K * (u * dist x y)
    refine (abs_sub_le _ (F (p t)) _).trans ((add_le_add h ht).trans ?_)
    exact le_of_eq (by ring)
  rw [abs_sub_comm]
  simpa [G,p] using done

end
end BLBC.Sweep.Paper
