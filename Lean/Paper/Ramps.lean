import Paper.Boundaries

/-! Approximate the rectangle indicator from above and below. The two
approximations are interchanged in the subtracted term. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset BLBC.Sweep.Local.Manuscript
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1500000
variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}
  {P J : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {r : ℕ × ℕ}
open BLBC.Sweep.Manuscript.First
open BLBC.Sweep.Paper
open BLBC.Sweep.Paper renaming rect → rankBox
variable {f g : C(Ends,ℝ)}
open BoundedContinuousFunction
variable {S : Set Pt} {ω : Process} {ν : Measure Details} {φ : ℕ → ℕ}


def radius (j : ℕ) := 1/((j:ℝ)+1)
lemma rad_pos (j) : 0 < radius j := by unfold radius; positivity

def upper (S : Set Pt) (j : ℕ) : C(Ends,ℝ) :=
  ⟨fun z => (thickenedIndicator (rad_pos j) S (xy z) : ℝ),
    NNReal.continuous_coe.comp ((thickenedIndicator (rad_pos j) S).continuous.comp xy_cont)⟩

def lower (S : Set Pt) (j : ℕ) : C(Ends,ℝ) := 1 - upper Sᶜ j

def ind (S : Set Pt) (z : Ends) : ℝ := S.indicator (fun _ => 1) (xy z)

lemma upper_mem (S : Set Pt) (j) (z) : upper S j z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨NNReal.coe_nonneg _,thickenedIndicator_le_one (rad_pos j) S (xy z)⟩

lemma lower_mem (S : Set Pt) (j) (z) : lower S j z ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h,h'⟩ := upper_mem Sᶜ j z
  change 1 - upper Sᶜ j z ∈ Set.Icc (0:ℝ) 1
  exact ⟨sub_nonneg.mpr h',sub_le_self _ h⟩

lemma approx (S : Set Pt) (j) (z : Ends) :
    lower S j z ≤ ind S z ∧ ind S z ≤ upper S j z := by
  by_cases h : xy z ∈ S
  · rw [ind,indicator_of_mem h]
    exact ⟨(lower_mem S j z).2,by
      change 1 ≤ (thickenedIndicator (rad_pos j) S (xy z) : ℝ)
      rw [thickenedIndicator_one _ _ h,NNReal.coe_one]⟩
  · rw [ind,indicator_of_notMem h]
    refine ⟨?_,(upper_mem S j z).1⟩
    have h' : xy z ∈ Sᶜ := h
    change 1 - (thickenedIndicator (rad_pos j) Sᶜ (xy z) : ℝ) ≤ 0
    rw [thickenedIndicator_one _ _ h',NNReal.coe_one,sub_self]

lemma upper_limit {z : Ends} (h : xy z ∉ frontier S) :
    Tendsto (fun j => upper S j z) atTop (𝓝 (ind S z)) := by
  have hh := tendsto_pi_nhds.mp
    (thickenedIndicator_tendsto_indicator_closure rad_pos tendsto_one_div_add_atTop_nhds_zero_nat S) (xy z)
  by_cases hz : xy z ∈ S
  · rw [indicator_of_mem (subset_closure hz)] at hh
    rw [ind,indicator_of_mem hz]
    exact (NNReal.continuous_coe.tendsto _).comp hh
  · have he : xy z ∉ closure S := fun hc => h ⟨hc,fun hi => hz (interior_subset hi)⟩
    rw [indicator_of_notMem he] at hh
    rw [ind,indicator_of_notMem hz]
    exact (NNReal.continuous_coe.tendsto _).comp hh

lemma lower_limit {z : Ends} (h : xy z ∉ frontier S) :
    Tendsto (fun j => lower S j z) atTop (𝓝 (ind S z)) := by
  have ht := (upper_limit (S := Sᶜ) (z := z) (by simpa using h)).const_sub 1
  have e : 1 - ind Sᶜ z = ind S z := by
    by_cases hz : xy z ∈ S <;> simp [ind,hz]
  rw [e] at ht
  exact ht

def exactTest (S : Set Pt) (B : ℕ) (z : Details) : ℝ :=
  ind S (ends z) - B * (if flags z then ind S (ends z) else 0)

lemma probe_eq (f g : C(Ends,ℝ)) (B : ℕ) (z : Details) :
    probe f g B z = f (ends z) - B * (if flags z then g (ends z) else 0) := by
  simp [probe,allTest,paid,hiddenTest]

lemma probe_limit {l u : ℕ → C(Ends,ℝ)} {z : Details}
    (hl : Tendsto (fun j => l j (ends z)) atTop (𝓝 (ind S (ends z))))
    (hu : Tendsto (fun j => u j (ends z)) atTop (𝓝 (ind S (ends z)))) (B : ℕ) :
    Tendsto (fun j => probe (l j) (u j) B z) atTop (𝓝 (exactTest S B z)) := by
  simp_rw [probe_eq,exactTest]
  split <;> first | exact hl.sub (hu.const_mul _) | exact hl.sub_const _

lemma probe_norm (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1) (hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1)
    (B : ℕ) (z : Details) : ‖probe f g B z‖ ≤ 1+B := by
  rw [probe_eq]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Real.norm_natCast,Real.norm_eq_abs,abs_of_nonneg (hf _).1]
  apply add_le_add (hf _).2
  apply mul_le_of_le_one_right (by positivity)
  split
  · rw [Real.norm_eq_abs,abs_of_nonneg (hg _).1]; exact (hg _).2
  · simp

lemma probe_limits {α : Type} [MeasurableSpace α] {μ : Measure α} {d : α → Details} {t : α → ℝ}
    (hd : Measurable d) (ht : Integrable t μ)
    (he : ∀ᵐ x ∂μ, pairAbscissas (d x) ∉ frontier S)
    {l u : ℕ → C(Ends,ℝ)} (hl : ∀ j z, l j z ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ j z, u j z ∈ Set.Icc (0:ℝ) 1)
    (hl' : ∀ {z}, xy z ∉ frontier S → Tendsto (fun j => l j z) atTop (𝓝 (ind S z)))
    (hu' : ∀ {z}, xy z ∉ frontier S → Tendsto (fun j => u j z) atTop (𝓝 (ind S z)))
    (B : ℕ) :
    Tendsto (fun j => ∫ x, t x * probe (l j) (u j) B (d x) ∂μ)
      atTop (𝓝 (∫ x, t x * exactTest S B (d x) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖t x‖*(1+B))
    (fun j => ht.aestronglyMeasurable.mul
      (((probe _ _ B).continuous.measurable.comp hd).aestronglyMeasurable))
    (ht.norm.mul_const _) (fun j => .of_forall fun x => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (probe_norm (hl j) (hu j) _ _) (norm_nonneg _)
  · filter_upwards [he] with x hx
    exact (probe_limit (l := l) (u := u) (z := d x) (hl' hx) (hu' hx) B).const_mul _

end
end BLBC.Sweep.Local.Paper
