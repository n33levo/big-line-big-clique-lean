import Paper.Equations
/-! Polynomial comparison and integration, supplied with the four
L² identities at zero from the preceding file. -/
namespace BLBC.Sweep.Fields.Paper
open Classical MeasureTheory Filter Topology Set Metric Second Manuscript
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 3200
variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {f w : Pt → Pt} {n : ℕ} {a c : ℝ}

variable {S : Set ℝ} {U V : Row} {x u v y : ℝ} {P Q R T : ℝ → ℝ}

lemma at_zero {J : ℝ → Row} (h : eqn S n J) (ha : a ∈ inner n)
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    ∃ c d, ∀ x ∈ S, J a x 0 = c+x*d :=
  ⟨_,_,fun x hx => interpolate hne (h a ha u hu v hv x hx)⟩

theorem shape (h : ∀ x ∈ S, Smooth (U x) ∧ Smooth (V x))
    (hj : equations S n U V) (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    ∃ P Q R T, Shape S n U V P Q R T := by
  let P := fun y => intercept u v (V u y) (V v y)
  let Q := fun y => gradient u v (V u y) (V v y)
  let H : Row := fun x y => x * deriv (V x) y - U x y
  let R := fun y => -intercept u v (H u y) (H v y)
  let T := fun y => deriv P y - gradient u v (H u y) (H v y)
  have hP : Smooth P := intercept_smooth (h u hu).2 (h v hv).2 u v
  have hQ : Smooth Q := gradient_smooth (h u hu).2 (h v hv).2 u v
  have hH (x) (hx : x ∈ S) : Smooth (H x) :=
    (contDiff_const.mul (smooth_deriv (h x hx).2)).sub (h x hx).1
  have hR : Smooth R := (intercept_smooth (hH _ hu) (hH _ hv) u v).neg
  have hT : Smooth T := (smooth_deriv hP).sub (gradient_smooth (hH _ hu) (hH _ hv) u v)
  refine ⟨P,Q,R,T,⟨hP,hQ,hR,hT⟩,?_⟩
  intro x hx
  have he (y : ℝ) (hy : y ∈ inner n) : V x y = P y + x * Q y := by
    have he' := interpolate hne (hj.1 _ hy _ hu _ hv _ hx)
    simpa only [J0,zero_mul,add_zero,sub_zero] using he'
  intro y hy
  refine ⟨he y hy,?_⟩
  have hd : deriv (V x) y = deriv P y + x * deriv Q y :=
    local_deriv (B := fun t => P t+x*Q t) hy he (has_d (h x hx).2 y)
      ((has_d hP y).add ((has_d hQ y).const_mul x))
  have e : x * deriv (V x) y - U x y =
      intercept u v (H u y) (H v y) + x * gradient u v (H u y) (H v y) := by
    have he' := interpolate hne (hj.2.1 _ hy _ hu _ hv _ hx)
    simpa only [J1,zero_mul,add_zero,sub_zero] using he'
  dsimp only [R,T]
  rw [hd] at e
  linarith

lemma second_coefficients (hr : ∀ x ∈ S, Smooth (U x) ∧ Smooth (V x))
    (hj : equations S n U V) (hs : S.Infinite)
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) (h : Shape S n U V P Q R T)
    (hy : y ∈ inner n) :
    deriv (deriv P) y = 2 * deriv T y ∧ deriv (deriv Q) y = 0 := by
  have h₁ := h.diff hr
  have h₂ := h₁.diff (fun x hx =>
    ⟨smooth_deriv (hr x hx).1,smooth_deriv (hr x hx).2⟩)
  obtain ⟨c,d,he⟩ := at_zero hj.2.2.1 hy hu hv hne
  have hc : deriv (deriv P) y - 2 * deriv T y = 0 ∧ -deriv (deriv Q) y = 0 := by
    apply cubic hs (c := c) (d := d + 2 * deriv R y)
    intro x hx
    have hh := he x hx
    simp only [J2,zero_mul,add_zero,sub_zero] at hh
    have hv' := (h₂.2 x hx y hy).1
    have hu' := (h₁.2 x hx y hy).2
    unfold D at hv' hu'
    rw [hv',hu'] at hh
    linarith
  exact ⟨sub_eq_zero.mp hc.1,neg_eq_zero.mp hc.2⟩

lemma same_smooth (h : ∀ x ∈ S, Smooth (U x) ∧ Smooth (V x)) (k : ℕ) :
    ∀ x ∈ S, Smooth ((D^[k] U) x) ∧ Smooth ((D^[k] V) x) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro x hx
    simp only [Function.iterate_succ_apply']
    exact ⟨smooth_deriv (ih x hx).1,smooth_deriv (ih x hx).2⟩

theorem coefficient_identities (hr : ∀ x ∈ S, Smooth (U x) ∧ Smooth (V x))
    (hj : equations S n U V) (hs : S.Infinite)
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) (h : Shape S n U V P Q R T) :
    Identities n P Q R T := by
  have hh {z : ℝ} (hz : z ∈ inner n) := second_coefficients hr hj hs hu hv hne h hz
  have h₁ := h.diff hr
  have h₂ := h₁.diff (Paper.same_smooth hr 1)
  have h₃ := h₂.diff (Paper.same_smooth hr 2)
  intro y hy
  have hP := local_deriv (A := deriv (deriv P)) (B := fun z => 2 * deriv T z)
    hy (fun _ h' => (hh h').1) (has_d h₂.1.1 y)
    ((has_d h₁.1.2.2.2 y).const_mul 2)
  have hQ := local_deriv (A := deriv (deriv Q)) (B := fun _ => (0:ℝ))
    hy (fun _ h' => (hh h').2) (has_d h₂.1.2.1 y) (hasDerivAt_const y 0)
  obtain ⟨c,d,he⟩ := at_zero hj.2.2.2 hy hu hv hne
  have hc : -3*deriv (deriv R) y = 0 ∧
      deriv (deriv (deriv P)) y - 3*deriv (deriv T) y = 0 := by
    apply cubic hs (c := c) (d := d)
    intro x hx
    have ht := he x hx
    simp only [J3,zero_mul,add_zero,sub_zero] at ht
    have hv' := (h₃.2 x hx y hy).1
    have hu' := (h₂.2 x hx y hy).2
    unfold D at hv' hu'
    rw [hv',hu',hQ] at ht
    linarith
  exact ⟨(hh hy).1,(hh hy).2,by linarith [hc.1],by linarith [hc.2],by linarith [hc.2]⟩

theorem smoothed_projective (hf : Measurable f) (hw : Measurable w)
    (hc : ∀ᵐ x ∂ξ, Column f w x) (n : ℕ) :
    ∃ M, ∀ᵐ x ∂ξ, ∀ y ∈ inner n, smooth w n x y = asField M (x,y) := by
  obtain ⟨S,hS,hr,hj⟩ := simultaneous hf hw hc n
  obtain ⟨v,hv⟩ := hS.exists
  obtain ⟨u,hu,hne⟩ := (hS.and (other v)).exists
  obtain ⟨P,Q,R,T,h⟩ := shape hr hj hu hv hne
  obtain ⟨M,hM⟩ := projective_on_inner h
    (Paper.coefficient_identities hr hj (typical_infinite hS) hu hv hne h)
  exact ⟨M,hS.mono fun x hx => hM x hx⟩

end
end BLBC.Sweep.Fields.Paper
