import BLBC.Section8.Fixed

/-!
# Shifted rectangular averages on a probability space with a lattice action
-/
namespace BLBC.Sweep.Spatial
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 550000

abbrev Site := ℤ × ℤ
def east : Site := (1,0)
def north : Site := (0,1)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {τ : Site → Ω → Ω} (ht : ∀ g, MeasurePreserving (τ g) μ μ)
  (hz : ∀ x, τ 0 x = x) (ha : ∀ i j x, τ i (τ j x) = τ (i+j) x)

def op (g : Site) := pull 1 (ht g)

def block (a b : ℕ) (g : Site) (f : Lp ℝ 1 μ) :=
  op ht g (avg (op ht east) a (avg (op ht north) b f))

include hz in
lemma op_zero (f : Lp ℝ 1 μ) : op ht 0 f = f := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving f (ht 0)).trans
    (ae_of_all _ fun x => congrArg f (hz x))

include ha in
lemma op_add (i j : Site) (f : Lp ℝ 1 μ) : op ht i (op ht j f) = op ht (i+j) f := by
  apply Lp.ext
  have h₁ := Lp.coeFn_compMeasurePreserving (op ht j f) (ht i)
  have h₂ := (ht i).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f (ht j))
  have h₃ := Lp.coeFn_compMeasurePreserving f (ht (i+j))
  refine h₁.trans (Filter.EventuallyEq.trans h₂ (Filter.EventuallyEq.trans ?_ h₃.symm))
  exact ae_of_all _ fun x => congrArg f ((ha j i x).trans (by rw [add_comm j]))

include ha in
lemma op_commute (i j : Site) : Function.Commute (op ht i) (op ht j) := by
  intro f
  rw [op_add ht ha,op_add ht ha,add_comm]

include hz ha in
lemma op_iterate (i : Site) (n : ℕ) (f : Lp ℝ 1 μ) :
    (op ht i)^[n] f = op ht (n • i) f := by
  induction n with
  | zero => rw [zero_smul,op_zero ht hz]; rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,op_add ht ha,succ_nsmul,add_comm]

include hz ha in
lemma op_int (i : Site) {f : Lp ℝ 1 μ} (h : op ht i f = f) (k : ℤ) :
    op ht (k • i) f = f := by
  have hp (n : ℕ) : op ht (n • i) f = f := by
    rw [← op_iterate ht hz ha]
    exact Function.IsFixedPt.iterate h n
  cases k with
  | ofNat n => simpa using hp n
  | negSucc n =>
    have he : op ht (-((n+1) • i)) f = f := by
      have hh := op_add ht ha (-((n+1) • i)) ((n+1) • i) f
      rwa [hp,neg_add_cancel,op_zero ht hz] at hh
    simpa only [Int.negSucc_eq,neg_smul,← Nat.cast_succ,natCast_zsmul] using he

include hz ha in
lemma op_fixed {f : Lp ℝ 1 μ} (hx : op ht east f = f) (hy : op ht north f = f) (i : Site) :
    op ht i f = f := by
  have he : i.1 • east + i.2 • north = i := by ext <;> simp [east,north]
  exact (congrArg (fun j => op ht j f) he.symm).trans
    ((op_add ht ha _ _ _).symm.trans ((congrArg (op ht _) (op_int ht hz ha north hy i.2)).trans
      (op_int ht hz ha east hx i.1)))

include hz ha in
theorem block_limit [IsProbabilityMeasure μ] (f : Lp ℝ 1 μ) :
    ∃ y : Lp ℝ 1 μ, (∀ i, op ht i y = y) ∧
      ∀ (a b : ℕ → ℕ) (g : ℕ → Site), Tendsto a atTop atTop → Tendsto b atTop atTop →
        Tendsto (fun n => block ht (a n) (b n) (g n) f) atTop (𝓝 y) := by
  obtain ⟨u,hu⟩ := avg_converges (ht north) f
  obtain ⟨y,hy⟩ := avg_converges (ht east) u
  have hfix := op_fixed ht hz ha (avg_fixed hy)
    (fixed_avg (op_commute ht ha north east) (avg_fixed hu) hy)
  refine ⟨y,hfix,?_⟩
  intro a b g ha' hb'
  rw [tendsto_iff_dist_tendsto_zero]
  refine (tendsto_iff_dist_tendsto_zero.mp (rectangular hu hy ha' hb')).congr' ?_
  filter_upwards with n
  unfold block
  exact ((op ht (g n)).isometry.dist_eq _ y).symm.trans
    (congrArg (dist _) (hfix _))

end
end BLBC.Sweep.Spatial

