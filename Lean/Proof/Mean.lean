import BLBC.Section8.Action

/-! Page 21. The joint mean for the two lattice generators in L².
Averages kill differences in either direction by telescoping and
contraction. The closed span of the differences is the orthogonal
complement of the joint invariant subspace. -/
namespace BLBC.Sweep.Spatial.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset Function
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

section Normed
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : E →ₗᵢ[ℝ] E}

def rect (S T : E →ₗᵢ[ℝ] E) (n : ℕ × ℕ) (x : E) := avg S n.1 (avg T n.2 x)

lemma rect_add (n : ℕ × ℕ) (x y : E) :
    rect S T n (x+y) = rect S T n x + rect S T n y := by
  simp only [rect,avg_add]

lemma rect_lip (S T : E →ₗᵢ[ℝ] E) (n : ℕ × ℕ) : LipschitzWith 1 (rect S T n) := by
  have h := (avg_lip S n.1).comp (avg_lip T n.2)
  rw [one_mul] at h
  exact h

lemma telescope (T : E →ₗᵢ[ℝ] E) (x : E) :
    Tendsto (fun n => avg T n (T x - x)) atTop (𝓝 0) := by
  have hb : Bornology.IsBounded (Set.range (fun n => id (T^[n] x))) := by
    refine Metric.isBounded_range_iff.mpr ⟨‖x‖+‖x‖,fun i j => ?_⟩
    simpa only [iter_norm,id_eq] using dist_le_norm_add_norm (T^[i] x) (T^[j] x)
  have he : ∀ n y z, T^[n] (y-z) = T^[n] y - T^[n] z := iterate_map_sub (T : E →+ E)
  simpa only [avg,birkhoffAverage,birkhoffSum,id_eq,he,Finset.sum_sub_distrib,smul_sub]
    using tendsto_birkhoffAverage_apply_sub_birkhoffAverage ℝ (f := T) (g := id) (x := x) hb

lemma rect_comm (hc : Function.Commute S T) (n : ℕ × ℕ) (x : E) :
    rect S T n x = rect T S n.swap x := by
  have h (i : ℕ) : S^[i] (avg T n.2 x) = avg T n.2 (S^[i] x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',ih,commute_avg hc,iterate_succ_apply']
  unfold rect
  conv_lhs => rw [avg,birkhoffAverage,birkhoffSum]
  simp only [id_eq,h]
  simp only [id_eq,avg,birkhoffAverage,birkhoffSum,Prod.fst_swap,Prod.snd_swap]
  have hmap (k : ℕ) : ∀ (a : ℝ) (b : E), T^[k] (a • b) = a • T^[k] b := by
    intro a b
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply',ih,map_smul,iterate_succ_apply']
  have hsum (k : ℕ) (m : ℕ) :
      T^[k] (∑ i ∈ Finset.range m, S^[i] x) = ∑ i ∈ Finset.range m, T^[k] (S^[i] x) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [iterate_succ_apply',ih,map_sum]
  simp_rw [hmap,hsum,← Finset.smul_sum]
  rw [Finset.sum_comm,smul_comm]

lemma shrink_right (S T : E →ₗᵢ[ℝ] E) (x : E) :
    Tendsto (fun n => rect S T n (T x - x)) atTop (𝓝 0) := by
  have ht : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff_dist_tendsto_zero.mp ((telescope T x).comp ht)) (fun _ => dist_nonneg) ?_
  intro n
  have h := (avg_lip S n.1).dist_le_mul (avg T n.2 (T x - x)) 0
  have hz : avg S n.1 0 = 0 := by
    simp [avg,birkhoffAverage,birkhoffSum]
  rw [hz,NNReal.coe_one,one_mul] at h
  exact h

lemma shrink_left (hc : Function.Commute S T) (x : E) :
    Tendsto (fun n => rect S T n (S x - x)) atTop (𝓝 0) := by
  have hs : Tendsto (@Prod.swap ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd.prodMk tendsto_fst
  exact ((shrink_right T S x).comp hs).congr fun n => (rect_comm hc n _).symm

lemma rect_fixed {x : E} (hs : S x = x) (ht : T x = x) :
    Tendsto (fun n => rect S T n x) atTop (𝓝 x) := by
  have ha (U : E →ₗᵢ[ℝ] E) (hu : U x = x) (m : ℕ) (hm : 1 ≤ m) : avg U m x = x := by
    have h : Function.IsFixedPt U x := hu
    have h0 : (m:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
    simp [avg,birkhoffAverage,birkhoffSum,show ∀ i, U^[i] x = x from fun i => h.iterate i,
      ← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ h0]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1,1)] with n hn
  rw [rect,ha T ht _ hn.2,ha S hs _ hn.1]

end Normed

end
end BLBC.Sweep.Spatial.AsWritten
