import BLBC.Section8.Charges

/-! A compactly supported Lipschitz spatial test. Its mass is left
explicit until the final cancellation. The square uses the product norm. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

variable {P : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {ε : ℝ} {f : C(Ends,ℝ)}

def centre : Pt := (1,1)
def tent (z : Pt) := max (1-dist z centre) 0
lemma tent_nn (z) : 0 ≤ tent z := le_max_right _ _
lemma tent_le (z) : tent z ≤ 1 := max_le (sub_le_self _ dist_nonneg) zero_le_one
lemma tent_cont : Continuous tent := by unfold tent; fun_prop
lemma tent_dist (x y : Pt) : dist (tent x) (tent y) ≤ dist x y := by
  have h₁ := dist_triangle x y centre
  have h₂ := dist_triangle y x centre
  rw [dist_comm y x] at h₂
  have := dist_nonneg (x := x) (y := y)
  rw [Real.dist_eq,abs_le]
  unfold tent
  simp only [max_def]; split <;> split <;> constructor <;> linarith

def weight (n R : ℕ) (x q : Pt) := tent ((R:ℝ)⁻¹ • zoom n x q)
def reaches (n R : ℕ) (x : Pt) := zoom n x ⁻¹' region 0 (2*R)
def cost (Q : Set Pt) (n R : ℕ) := (volume Q).toReal⁻¹ * (((n:ℝ)^2)⁻¹ * (2*R:ℝ)^2)
def slopeCost (Q : Set Pt) (n R : ℕ) := 2 * cost Q n R * ((R:ℝ)⁻¹ * n)

lemma reaches_meas (n R : ℕ) (x) : MeasurableSet (reaches n R x) :=
  (region_meas _ _).preimage (zoom_cont _ _).measurable

lemma reaches_bound (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hn : 0 < n) (R : ℕ) (x : Pt) :
    (m : Measure Pt).real (reaches n R x) ≤ cost Q n R := by
  rw [Measure.real_def,hm]
  have hu := zoom_bound hn x Q (region 0 (2*R))
  rw [region_volume] at hu
  have h := ENNReal.toReal_mono (by finiteness) hu
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_natCast] at h
  push_cast at h
  exact h

lemma weight_integrable (m : ProbabilityMeasure Pt) (n R : ℕ) (x) :
    Integrable (weight n R x) (m : Measure Pt) := by
  have h : Continuous (weight n R x) :=
    tent_cont.comp ((continuous_const (y := (R:ℝ)⁻¹)).smul (zoom_cont n x))
  apply Integrable.of_bound h.aestronglyMeasurable 1
  filter_upwards with q
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ weight n R x q from tent_nn _)]
  exact tent_le _

lemma reaches_of_ne (hr : 0 < R) {x q} (h : weight n R x q ≠ 0) : q ∈ reaches n R x := by
  have hd : dist ((R:ℝ)⁻¹ • zoom n x q) centre < 1 :=
    sub_pos.mp (lt_of_not_ge fun h' => h (max_eq_right h'))
  rw [centre,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_lt,abs_lt] at hd
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,inv_mul_eq_div] at hd
  have hr' : 0 < (R:ℝ) := by positivity
  have hx : 0 < (zoom n x q).1 / R ∧ (zoom n x q).1 / R < 2 := by constructor <;> linarith
  have hy : 0 < (zoom n x q).2 / R ∧ (zoom n x q).2 / R < 2 := by constructor <;> linarith
  simp only [reaches,Set.mem_preimage,region,Set.mem_prod,Set.mem_Ico,Nat.cast_zero,
    Nat.cast_mul,Nat.cast_ofNat,zero_add]
  exact ⟨⟨((lt_div_iff₀ hr').mp hx.1).le.trans' (by simp),(div_lt_iff₀ hr').mp hx.2⟩,
    ⟨((lt_div_iff₀ hr').mp hy.1).le.trans' (by simp),(div_lt_iff₀ hr').mp hy.2⟩⟩

lemma weight_lip (n R : ℕ) (x y q : Pt) :
    dist (weight n R x q) (weight n R y q) ≤ (R:ℝ)⁻¹ * n * dist x y := by
  refine (tent_dist _ _).trans ?_
  rw [dist_smul₀,norm_inv,Real.norm_natCast,zoom,zoom,dist_smul₀,Real.norm_natCast,
    dist_sub_right,mul_assoc]

end
end BLBC.Sweep.Local.Manuscript
