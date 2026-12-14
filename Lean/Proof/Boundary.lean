import BLBC.Section8.Rectangular

/-! Page 22. Control all partially covered cells by their boundary
strip. For an a by b interior rectangle the strip has 2a+2b+4 cells.
Stationarity makes its normalized contribution vanish in L¹. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1700000


open Spatial

def fringe (a b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (a+2) ×ˢ Finset.range (b+2)) \ (Finset.Icc 1 a ×ˢ Finset.Icc 1 b)

lemma fringe_card (a b : ℕ) : (fringe a b).card = 2*a + 2*b + 4 := by
  have hs : Finset.Icc 1 a ×ˢ Finset.Icc 1 b ⊆ Finset.range (a+2) ×ˢ Finset.range (b+2) := by
    intro x hx
    simp only [mem_product,Finset.mem_Icc,Finset.mem_range] at hx ⊢
    omega
  rw [fringe,card_sdiff_of_subset hs,card_product,card_product,card_range,card_range,
    Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_sub_cancel]
  rw [Nat.sub_eq_iff_eq_add (by nlinarith)]
  ring

def rim (g : Site) (ij : ℕ × ℕ) := g + ((ij.1:ℤ)-1,(ij.2:ℤ)-1)

lemma hits_fringe (g h : Site) {a b : ℕ}
    (x : g.1-1 ≤ h.1 ∧ h.1 ≤ g.1+a) (y : g.2-1 ≤ h.2 ∧ h.2 ≤ g.2+b)
    (hp : ¬(g.1 ≤ h.1 ∧ h.1 < g.1+a ∧ g.2 ≤ h.2 ∧ h.2 < g.2+b)) :
    ∃ ij ∈ fringe a b, rim g ij = h := by
  refine ⟨((h.1-g.1+1).toNat,(h.2-g.2+1).toNat),?_,?_⟩
  · simp only [fringe,Finset.mem_sdiff,mem_product,Finset.mem_range,Finset.mem_Icc]
    omega
  ext <;> simp only [rim,Prod.fst_add,Prod.snd_add] <;> omega

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {τ : Site → Ω → Ω} (ht : ∀ g, MeasurePreserving (τ g) μ μ)
  {f : Ω → ℝ}

def margin (τ : Site → Ω → Ω) (a b : ℕ) (g : Site) (f : Ω → ℝ) (ω : Ω) :=
  (a:ℝ)⁻¹ * (b:ℝ)⁻¹ * ∑ ij ∈ fringe a b, ‖f (τ (rim g ij) ω)‖

omit [MeasurableSpace Ω] in
lemma margin_nonneg (a b : ℕ) (g : Site) (ω : Ω) : 0 ≤ margin τ a b g f ω := by
  unfold margin
  positivity

include ht in
lemma margin_integrable (hf : Integrable f μ) (a b : ℕ) (g : Site) :
    Integrable (margin τ a b g f) μ :=
  (integrable_finsetSum (fringe a b) (f := fun ij ω => ‖f (τ (rim g ij) ω)‖)
    fun _ _ => ((ht _).integrable_comp_of_integrable hf).norm).const_mul _

include ht in
theorem margin_mean (hf : Integrable f μ) (a b : ℕ) (g : Site) :
    (∫ ω, margin τ a b g f ω ∂μ) =
      (a:ℝ)⁻¹ * (b:ℝ)⁻¹ * ((2*a+2*b+4) * ∫ ω, ‖f ω‖ ∂μ) := by
  have h (ij : ℕ × ℕ) : (∫ ω, ‖f (τ (rim g ij) ω)‖ ∂μ) = ∫ ω, ‖f ω‖ ∂μ := by
    have h := ht (rim g ij)
    rw [← integral_map h.measurable.aemeasurable (f := fun x => ‖f x‖)
      (by rw [h.map_eq]; exact hf.norm.aestronglyMeasurable),h.map_eq]
  unfold margin
  rw [integral_const_mul,integral_finsetSum _ (f := fun ij ω => ‖f (τ (rim g ij) ω)‖)
    (fun ij _ => ((ht _).integrable_comp_of_integrable hf).norm)]
  simp only [h,sum_const,nsmul_eq_mul,fringe_card,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

variable {a b : ℕ → ℕ} (g : ℕ → Site) (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)

include ht ha hb in
theorem margin_L1 (hf : Integrable f μ) :
    Tendsto (fun n => eLpNorm (margin τ (a n) (b n) (g n) f) 1 μ) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => (a n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ha)
  have hj : Tendsto (fun n => (b n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hb)
  let C := ∫ ω, ‖f ω‖ ∂μ
  have hl := (((hi.const_mul 2).add (hj.const_mul 2)).add
    ((hi.mul hj).const_mul 4)).mul_const C
  simp only [mul_zero,zero_add,zero_mul] at hl
  have hv := ENNReal.tendsto_ofReal hl
  rw [ENNReal.ofReal_zero] at hv
  apply hv.congr'
  filter_upwards [ha.eventually (eventually_gt_atTop 0),hb.eventually (eventually_gt_atTop 0)]
      with n ha' hb'
  have hi' := margin_integrable ht hf (a n) (b n) (g n)
  rw [eLpNorm_one_eq_lintegral_eNorm hi'.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi']
  have he (x : Ω) : ‖margin τ (a n) (b n) (g n) f x‖ = margin τ (a n) (b n) (g n) f x :=
    Real.norm_of_nonneg (margin_nonneg _ _ _ _)
  simp only [he,margin_mean ht hf]
  congr 1
  unfold C
  have hu : (a n:ℝ) ≠ 0 := by positivity
  have hv : (b n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

variable (hz : ∀ x, τ 0 x = x) (hadd : ∀ i j x, τ i (τ j x) = τ (i+j) x)
  [IsProbabilityMeasure μ] {ι : Type} [Countable ι]

include ht hz hadd in
/-- One deterministic sequence works for all tests and all rectangular
sizes, even with arbitrary signed contributions from the fringe that are
dominated in absolute value by the indicated stationary cell counts. -/
theorem partial_rectangles (Z B : ι → Ω → ℝ) (hi : ∀ i, Integrable (Z i) μ)
    (hB : ∀ i, Integrable (B i) μ) (a b : ι → ℕ → ℕ) (g : ι → ℕ → Site)
    (hu : ∀ i, Tendsto (a i) atTop atTop) (hv : ∀ i, Tendsto (b i) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂μ, ∀ i, ∀ r : ℕ → ℝ,
      (∀ n, |r n| ≤ margin τ (a i n) (b i n) (g i n) (B i) ω) →
      Tendsto (fun k => rect τ (a i (φ k)) (b i (φ k)) (g i (φ k)) (Z i) ω + r (φ k))
        atTop (𝓝 (μ[Z i | invariant τ] ω)) := by
  let F : ι ⊕ ι → ℕ → Ω → ℝ := Sum.elim
    (fun i n => rect τ (a i n) (b i n) (g i n) (Z i))
    (fun i n => margin τ (a i n) (b i n) (g i n) (B i))
  let G : ι ⊕ ι → Ω → ℝ := Sum.elim (fun i => μ[Z i | invariant τ]) (fun _ => 0)
  have h (j : ι ⊕ ι) : TendstoInMeasure μ (F j) atTop (G j) := by
    cases j with
    | inl i => exact rect_in_measure ht hz hadd (hi i) (g i) (hu i) (hv i)
    | inr i =>
      apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      change Tendsto (fun n => eLpNorm (margin τ (a i n) (b i n) (g i n) (B i) - 0) 1 μ) _ _
      simp only [sub_zero]
      exact margin_L1 ht (g i) (hu i) (hv i) (hB i)
  obtain ⟨φ,hφ,hh⟩ := Spatial.diagonal h
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hh] with ω hω i r hr
  have hm : Tendsto (fun n => margin τ (a i (φ n)) (b i (φ n)) (g i (φ n)) (B i) ω)
      atTop (𝓝 0) := hω (.inr i)
  have he : Tendsto (fun n => r (φ n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hm.neg) hm
      (fun n => (abs_le.mp (hr (φ n))).1) (fun n => (abs_le.mp (hr (φ n))).2)
  have hl := (hω (.inl i)).add he
  rw [add_zero] at hl
  exact hl

include ht hz hadd in
/-- Side lengths in integer multiples of each rational mesh. Both
multipliers vary independently, with no change to the common subsequence. -/
theorem all_rectangles (Z B : ι → Ω → ℝ) (hi : ∀ i, Integrable (Z i) μ)
    (hB : ∀ i, Integrable (B i) μ) (a : ι → ℕ → ℕ) (g : ι → ℕ → Site)
    (hu : ∀ i, Tendsto (a i) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂μ, ∀ i (p q : ℕ),
      ∀ r : ℕ → ℕ × ℕ → ℝ, (∀ n ij, |r n ij| ≤ ‖B i (τ (rim (g i n) ij) ω)‖) →
      Tendsto (fun k =>
        let x := a i (φ k) * (p+1)
        let y := a i (φ k) * (q+1)
        rect τ x y (g i (φ k)) (Z i) ω +
          (x:ℝ)⁻¹ * (y:ℝ)⁻¹ * ∑ ij ∈ fringe x y, r (φ k) ij)
          atTop (𝓝 (μ[Z i | invariant τ] ω)) := by
  let J := ι × ℕ × ℕ
  have htend (i : ι) (r : ℕ) : Tendsto (fun n => a i n * (r+1)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ (Nat.succ_pos r)) (hu i)
  obtain ⟨φ,hφ,hw⟩ := partial_rectangles ht hz hadd (fun j : J => Z j.1)
    (fun j => B j.1) (fun j => hi j.1) (fun j => hB j.1)
    (fun j n => a j.1 n * (j.2.1+1)) (fun j n => a j.1 n * (j.2.2+1))
    (fun j => g j.1) (fun j => htend _ _) (fun j => htend _ _)
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hw] with ω hω i p q r hr
  refine hω (i,p,q) (fun n =>
    let x := a i n * (p+1)
    let y := a i n * (q+1)
    (x:ℝ)⁻¹ * (y:ℝ)⁻¹ * ∑ ij ∈ fringe x y, r n ij) ?_
  intro n
  dsimp only [margin]
  rw [abs_mul,abs_of_nonneg (show 0 ≤ ((a i n * (p+1) : ℕ):ℝ)⁻¹ *
    ((a i n * (q+1) : ℕ):ℝ)⁻¹ by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ij _ => hr n ij)

end
end BLBC.Sweep.Local.AsWritten
