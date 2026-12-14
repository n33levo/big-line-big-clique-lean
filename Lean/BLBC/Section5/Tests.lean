import BLBC.Section5.Fibers

/-!
# Coordinate tests and countably many approximations to half lines
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset BoundedContinuousFunction
open scoped NNReal ENNReal
noncomputable section

def clip : ℝ →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x => min (max x 0) 1) (by fun_prop) 1 fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
    exact min_le_right _ _

lemma clip_mem (x : ℝ) : clip x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

lemma clip_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clip x = x :=
  (min_eq_left (max_le hx.2 zero_le_one)).trans (max_eq_left hx.1)

lemma clip_lip : LipschitzWith 1 clip :=
  ((show LipschitzWith 1 (fun x : ℝ => x) by intro x y; simp).max_const 0).min_const 1

def ramp (a : ℚ) (n : ℕ) : ℝ →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x => clip (1 - (n:ℝ)*(x-a))) (by fun_prop) 1 fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (clip_mem _).1]
    exact (clip_mem _).2

lemma ramp_lip (a : ℚ) (n : ℕ) : LipschitzWith n (ramp a n) := by
  have h : LipschitzWith n (fun x : ℝ => 1 - (n:ℝ)*(x-a)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq,NNReal.coe_natCast]
    rw [show 1 - (n:ℝ)*(x-a) - (1 - (n:ℝ)*(y-a)) = -(n:ℝ)*(x-y) by ring,
      abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  have hc := clip_lip.comp h
  rw [one_mul] at hc
  exact hc

def ind (S : Set ℝ) : ℝ → ℝ := S.indicator (fun _ => 1)

lemma ramp_limit (a : ℚ) (x : ℝ) :
    Tendsto (fun n => ramp a n x) atTop (𝓝 (ind (Set.Iic (a:ℝ)) x)) := by
  apply tendsto_const_nhds.congr'
  by_cases hx : x ≤ a
  · filter_upwards with n
    have h : 1 ≤ 1 - (n:ℝ)*(x-a) :=
      by linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) (sub_nonpos.mpr hx)]
    rw [ind,Set.indicator_of_mem (Set.mem_Iic.mpr hx)]
    exact (min_eq_right (h.trans (le_max_left _ _))).symm
  · have hp : 0 < x - a := sub_pos.mpr (lt_of_not_ge hx)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / (x-a)))] with n hn
    have h := sub_nonpos.mpr ((div_le_iff₀ hp).mp hn)
    rw [ind,Set.indicator_of_notMem (mt Set.mem_Iic.mp hx)]
    change 0 = min (max (1 - (n:ℝ)*(x-a)) 0) 1
    rw [max_eq_right h,min_eq_left zero_le_one]

def coord (b : Bool) : ℝ →ᵇ ℝ := if b then clip else const ℝ 1

lemma coord_lip (b : Bool) : LipschitzWith 1 (coord b) := by
  cases b
  · intro x y
    simp [coord]
  · exact clip_lip

lemma potential_coord {P : Finset Pt} (hn : 2 ≤ P.card) {x : Pt} (hx : x ∈ zonogon P) (b : Bool) :
    potential P (coord b) x = if b then x.2 else x.1 := by
  cases b
  · exact (potential_coordinates hn hx).1
  · refine Eq.trans ?_ (potential_coordinates hn hx).2
    unfold potential weighted
    apply congrArg (· / (P.card:ℝ)) (sum_congr rfl ?_)
    intro i hi
    exact congrArg (coefficients P x i * ·) (clip_eq ⟨(R_pos hi).le,R_le hi⟩)

lemma coord_partials {A : ℕ → Finset Pt} (hn : Tendsto (fun n => (A n).card) atTop atTop)
    {F : Pt → ℝ} (b : Bool)
    (hl : ∀ S : Set Pt, IsCompact S → S ⊆ Ω →
      TendstoUniformlyOn (fun n => potential (A n) (coord b)) F atTop S)
    {q : Pt} (hq : q ∈ Ω) :
    partials F q = if b then (0,1) else (1,0) := by
  have he : F =ᶠ[𝓝 q] (if b then Prod.snd else Prod.fst) := by
    filter_upwards [omega_open.mem_nhds hq] with x hx
    have hs : ({x} : Set Pt) ⊆ Ω := Set.singleton_subset_iff.mpr hx
    apply tendsto_nhds_unique_of_eventuallyEq
      ((hl {x} isCompact_singleton hs).tendsto_at (Set.mem_singleton x)) tendsto_const_nhds
    filter_upwards [hn.eventually (eventually_ge_atTop 2),
      compact_inside isCompact_singleton hs hn] with n hp hz
    exact (potential_coord hp (hz (Set.mem_singleton x)) b).trans (by cases b <;> rfl)
  unfold partials
  rw [he.fderiv_eq]
  cases b <;> simp [fderiv_fst,fderiv_snd]

end
end BLBC.Sweep
