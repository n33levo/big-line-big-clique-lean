import BLBC.Section7.Joint

/-!
# The limiting prefix map and the matrix of moments
-/
namespace BLBC.Sweep.Second
open MeasureTheory Filter Topology Set
noncomputable section

def line (p : Pt) (x : ℝ) := p.1 + p.2*x
def domain := {p : Pt | ∀ x ∈ Icc (0:ℝ) 1, line p x ∈ Ioo (0:ℝ) 1}

def meanX (ξ : Measure ℝ) := ∫ x, x ∂ξ
def momentXX (ξ : Measure ℝ) := ∫ x, x^2 ∂ξ
def detA (ξ : Measure ℝ) := momentXX ξ - meanX ξ ^ 2
def linear (ξ : Measure ℝ) (p : Pt) :=
  (p.1 + p.2 * meanX ξ,p.1 * meanX ξ + p.2 * momentXX ξ)
def inverse (ξ : Measure ℝ) (q : Pt) :=
  ((q.1 * momentXX ξ - q.2 * meanX ξ)/detA ξ,(q.2-q.1*meanX ξ)/detA ξ)
def Φ (ξ : Measure ℝ) (p : Pt) :=
  (∫ x, clip (line p x) ∂ξ,∫ x, x * clip (line p x) ∂ξ)

variable {ξ : Measure ℝ} {p q : Pt}

lemma line_cont (p : Pt) : Continuous (line p) := by unfold line; fun_prop

lemma line_ne [NullSingletonClass ξ] (hpq : p ≠ q) :
    ∀ᵐ x ∂ξ, line p x ≠ line q x := by
  by_cases h : p.2 = q.2
  · filter_upwards with x hx
    unfold line at hx
    rw [h] at hx
    exact hpq (Prod.ext (add_right_cancel hx) h)
  have ha : ∀ᵐ x ∂ξ, x ∉ ({(q.1-p.1)/(p.2-q.2)} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  filter_upwards [ha] with x hx he
  apply hx
  apply (eq_div_iff (sub_ne_zero.mpr h)).mpr
  unfold line at he
  linarith only [he]

variable [IsProbabilityMeasure ξ]

lemma integrable_on_unit (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) {f : ℝ → ℝ} (h : Continuous f) :
    Integrable f ξ := by
  have hi : IntegrableOn f (Icc (0:ℝ) 1) ξ := h.continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hξ] at hi

lemma positive_integral {f : ℝ → ℝ} (hi : Integrable f ξ) (h : ∀ᵐ x ∂ξ, 0 < f x) :
    0 < ∫ x, f x ∂ξ := by
  have hn : 0 ≤ᵐ[ξ] f := h.mono fun _ hx => hx.le
  apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
  intro he
  obtain ⟨x,hx,hz⟩ := (h.and ((integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm)).exists
  exact hx.ne' hz

lemma det_pos [NullSingletonClass ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) :
    0 < detA ξ := by
  have hx : ∀ᵐ x ∂ξ, x ∉ ({meanX ξ} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  have hi : Integrable (fun x : ℝ => x) ξ := integrable_on_unit hξ continuous_id
  have hi' : Integrable (fun x : ℝ => x^2) ξ := integrable_on_unit hξ (by fun_prop)
  have hp : 0 < ∫ x, (x^2 - (2*meanX ξ)*x) + (meanX ξ)^2 ∂ξ := by
    apply positive_integral (integrable_on_unit hξ (by fun_prop))
    filter_upwards [hx] with x h
    have hh : x - meanX ξ ≠ 0 := sub_ne_zero.mpr h
    linarith only [sq_pos_of_ne_zero hh]
  have hir : Integrable (fun x : ℝ => x^2 - (2*meanX ξ)*x) ξ := hi'.sub (hi.const_mul _)
  rw [integral_add hir (integrable_const _),
    integral_sub hi' (hi.const_mul _),integral_const_mul _ (fun x : ℝ => x),integral_const] at hp
  simp only [probReal_univ,one_smul,meanX] at hp
  unfold detA momentXX meanX
  linarith only [hp]

omit [IsProbabilityMeasure ξ] in
lemma inverse_left (hd : 0 < detA ξ) (p : Pt) : inverse ξ (linear ξ p) = p := by
  ext <;> simp only [inverse,linear] <;> field_simp <;> unfold detA <;> ring

omit [IsProbabilityMeasure ξ] in
lemma inverse_right (hd : 0 < detA ξ) (p : Pt) : linear ξ (inverse ξ p) = p := by
  ext <;> simp only [inverse,linear] <;> field_simp <;> unfold detA <;> ring

lemma interior_linear (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hp : p ∈ domain) :
    Φ ξ p = linear ξ p := by
  have hi : Integrable (fun x : ℝ => x) ξ := integrable_on_unit hξ continuous_id
  have hi' : Integrable (fun x : ℝ => x^2) ξ := integrable_on_unit hξ (by fun_prop)
  have he : ∀ᵐ x ∂ξ, clip (line p x) = line p x :=
    hξ.mono fun x hx => clip_eq (Ioo_subset_Icc_self (hp x hx))
  apply Prod.ext
  · refine (integral_congr_ae he).trans ?_
    simp only [line,linear,meanX,integral_add (integrable_const _) (hi.const_mul _),
      integral_const,probReal_univ,one_smul]
    rw [integral_const_mul _ (fun x : ℝ => x)]
  · have h : ∀ᵐ x ∂ξ, x * clip (line p x) = p.1*x + p.2*x^2 := by
      filter_upwards [he] with x h
      rw [h,line]
      ring
    refine (integral_congr_ae h).trans ?_
    rw [integral_add (hi.const_mul _) (hi'.const_mul _),integral_const_mul,integral_const_mul]
    rfl

end
end BLBC.Sweep.Second
