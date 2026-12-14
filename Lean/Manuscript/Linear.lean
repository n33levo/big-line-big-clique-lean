import Manuscript.Edges

/-! Identification of the locally uniform limit by all its weak
gradient averages, followed by Arzelà–Ascoli. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

open Spatial
variable {ω : Process} {i : Test} {b : Bool} {g : Grid} {a r : ℕ}

def G (π : ProbabilityMeasure Process) (i : Test) (ω : Process) : Pt :=
  (gradient π i true ω,gradient π i false ω)

lemma grid_const (H : Grid → ℝ) (hs : ∀ g b, H (g + axisDir b) = H g) (g : Grid) :
    H g = H 0 := by
  have he (g : Grid) (b : Bool) (n : ℤ) : H (g + n • axisDir b) = H g := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [add_smul,one_smul,← add_assoc,hs,ih]
    | pred n ih =>
      rw [← hs (g + _ • _) b,add_assoc,sub_smul,one_smul,sub_add_cancel,ih]
  have h : (0 : Grid) + g.1 • axisDir true + g.2 • axisDir false = g := by
    ext <;> simp [axisDir,east,north]
  exact (congrArg H h.symm).trans ((he _ _ _).trans (he _ _ _))

lemma affine_of_edges {Y : C(Pt,ℝ)} (hy : Y 0 = 0) (v : Pt)
    (h : ∀ d g b, Y (node d (g + axisDir b)) - Y (node d g) =
      (denom d:ℝ)⁻¹ * evalGrad v (vector (axisDir b))) : Y = ⟨evalGrad v,(evalGrad v).continuous⟩ := by
  have hn (d : ℕ) (g : Grid) : Y (node d g) = evalGrad v (node d g) := by
    let H := fun s => Y (node d s) - evalGrad v (node d s)
    have hs (s : Grid) (b : Bool) : H (s + axisDir b) = H s := by
      have e : node d (s + axisDir b) = node d s + (denom d:ℝ)⁻¹ • vector (axisDir b) := by
        rw [node,vector_add,smul_add]; rfl
      have h' := h d s b
      unfold H
      rw [e,map_add (evalGrad v),map_smul (evalGrad v),smul_eq_mul]
      rw [e] at h'
      linarith
    have he := grid_const H hs g
    have hv : node d 0 = 0 := by rw [node,vector_zero,smul_zero]
    unfold H at he
    rw [hv,hy,map_zero,sub_zero] at he
    exact sub_eq_zero.mp he
  ext x
  let s := fun d => node d (grid ((denom d:ℝ) • x))
  have ht : Tendsto s atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h₀ : Tendsto (fun d => (denom d:ℝ)⁻¹) atTop (𝓝 0) := by
      exact (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1) : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop).inv_tendsto_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀
      (fun _ => dist_nonneg) (fun d => (dist_comm _ _).le.trans (near_node d x))
  exact tendsto_nhds_unique ((Y.continuous.tendsto x).comp ht)
    ((((evalGrad v).continuous.tendsto x).comp ht).congr' (.of_forall fun d => (hn d _).symm))

lemma scale_secant (i : Test) (b : Bool) (g : Grid) (ω : Process) {n d : ℕ} (h : denom d ≤ n) :
    blow i ω n.factorial (node d (g + axisDir b)) - blow i ω n.factorial (node d g) =
    (denom d:ℝ)⁻¹ * secant i b (width d n • g) (width d n) ω := by
  rw [blow_node _ _ _ h,blow_node _ _ _ h,secant,← smul_add,vector_nsmul,vector_nsmul,
    blow,blow,mul_sub,mul_sub]

lemma gradient_axis (π : ProbabilityMeasure Process) (i : Test) (ω : Process) (b : Bool) :
    evalGrad (G π i ω) (vector (axisDir b)) = gradient π i b ω := by
  cases b <;> simp [evalGrad_apply,G,vector,axisDir,east,north]

theorem linear_limits (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process)) :
    ∃ (G : Test → Process → Pt) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ i, Measurable (G i)) ∧
      ∀ᵐ ω ∂(π : Measure Process), ∀ i K, IsCompact K →
        TendstoUniformlyOn (fun k => blow i ω (φ k).factorial) (evalGrad (G i ω)) atTop K := by
  obtain ⟨φ,hφ,hw⟩ := edges ht
  refine ⟨G π,φ,hφ,fun i => (gradient_meas _ _ _).prodMk (gradient_meas _ _ _),?_⟩
  filter_upwards [hw] with ω hω i
  let X := fun k => (⟨blow i ω (φ k).factorial,(blow_lip _ _ _).continuous⟩ : C(Pt,ℝ))
  have hx (k) : X k ∈ anchored (bound i) :=
    ⟨blow_lip _ _ _,by simp [X,blow,U_zero]⟩
  suffices Tendsto X atTop (𝓝 (⟨evalGrad (G π i ω),(evalGrad (G π i ω)).continuous⟩ : C(Pt,ℝ))) from
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp this
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨Y,hY,ms,hms,hy⟩ := (anchored_compact _).tendsto_subseq (x := X ∘ ns) (fun j => hx _)
  have hσ := hns.comp hms.tendsto_atTop
  have e : Y = (⟨evalGrad (G π i ω),(evalGrad (G π i ω)).continuous⟩ : C(Pt,ℝ)) := by
    apply affine_of_edges hY.2
    intro d g b
    rw [gradient_axis]
    have h₁ (x : Pt) := (continuous_eval_const x).continuousAt.tendsto.comp hy
    refine tendsto_nhds_unique ((h₁ (node d (g + axisDir b))).sub (h₁ (node d g)))
      ((((hω i d g b).comp hσ).const_mul (denom d:ℝ)⁻¹).congr' ?_)
    filter_upwards [(hφ.tendsto_atTop.comp hσ).eventually (eventually_ge_atTop (denom d))]
      with k hk using (scale_secant i b g ω hk).symm
  exact ⟨ms,e ▸ hy⟩

end
end BLBC.Sweep.Local.Manuscript
