import BLBC.Section7.FiberLaw

/-!
# Identification of the density on the interior prefix region
-/
namespace BLBC.Sweep.Second
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

def sampled (ξ : Measure ℝ) (F : PairData → ℝ≥0∞) (e : Endpoints) :=
  if e.1.1.1 < e.2.1.1 then F (limitData ξ e) else 0

def InteriorTest {E : Type} [Zero E] (ξ : Measure ℝ) (F : PairData → E) : Prop :=
  ∀ q, q ∉ linear ξ '' domain → ∀ b, F (q,b) = 0

variable {ξ : Measure ℝ} {κ : VelocityKernel} {F : PairData → ℝ≥0∞} {x : Pt}

lemma sampled_meas (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (hf : Measurable F) : Measurable (sampled ξ F) :=
  Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
    (hf.comp limitData_meas) measurable_const

lemma sampled_line (ξ : Measure ℝ) (h : x.1 < x.2) (p : Pt) (v : Pt × Pt) :
    sampled ξ F (weave (positions p x) v) = F (Φ ξ p,weave x v) := by
  have hj : joinParam (weave (positions p x) v) = p := height_join h p
  rw [sampled,ite_eq_left (show (weave (positions p x) v).1.1.1 <
    (weave (positions p x) v).2.1.1 from h),limitData,hj]
  rfl

lemma average_zero (ξ : Measure ℝ) (κ : VelocityKernel) (h : ¬ x.1 < x.2) (z : Pt) :
    average κ (sampled ξ F) (weave x z) = 0 := by
  unfold average
  simp [sampled,weave,h]

variable [IsProbabilityMeasure ξ] [NullSingletonClass ξ]

lemma conditional_eq (κ : VelocityKernel) (hξ : ∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1)
    (hs : InteriorTest ξ F) (hx : x ∈ square) (h : x.1 < x.2) (q : Pt) :
    square.indicator (fun z => average κ (sampled ξ F) (weave x z))
        (heights x (inverse ξ q)) = conditional ξ κ F q x := by
  have hd := det_pos hξ
  have ha : average κ (sampled ξ F) (positions (inverse ξ q) x) = conditional ξ κ F q x := by
    unfold average conditional
    dsimp only
    apply lintegral_congr
    intro v
    rw [sampled_line ξ h]
    by_cases hp : inverse ξ q ∈ domain
    · rw [interior_linear hξ hp,inverse_right hd]
    · rw [hs _ (mt (preimage hξ _).mp hp),hs _ (mt (linear_preimage hd q).mp hp)]
  by_cases hp : heights x (inverse ξ q) ∈ square
  · rw [indicator_of_mem hp]
    exact ha
  have hout : q ∉ linear ξ '' domain := fun hm =>
    hp (heights_in hx ((linear_preimage hd q).mp hm))
  rw [indicator_of_notMem hp]
  simp only [conditional,hs q hout,lintegral_zero]

lemma height_integral_eq (κ : VelocityKernel) [IsMarkovKernel κ]
    (hξ : ∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) (hf : Measurable F) (hs : InteriorTest ξ F)
    (hx : x ∈ square) :
    (∫⁻ z, average κ (sampled ξ F) (weave x z) ∂unitVolume.prod unitVolume) =
      ∫⁻ q, jac ξ x * conditional ξ κ F q x := by
  by_cases h : x.1 < x.2
  · have hg : Measurable (fun z : Pt => average κ (sampled ξ F) (weave x z)) :=
      (average_meas κ (sampled_meas ξ hf)).comp (by unfold weave; fun_prop)
    rw [substitute (det_pos hξ) h hg]
    exact lintegral_congr fun q => congrArg _ (conditional_eq κ hξ hs hx h q)
  · simp only [average_zero ξ κ h,jac_zero (det_pos hξ) h,zero_mul,lintegral_zero]

omit [NullSingletonClass ξ] in
lemma square_ae (hξ : ∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) : ∀ᵐ x ∂ξ.prod ξ, x ∈ square :=
  (Measure.ae_prod_iff_ae_ae square_compact.measurableSet).mpr
    (hξ.mono fun _ hx => hξ.mono fun _ hy => ⟨hx,hy⟩)

theorem density [IsMarkovKernel κ] {μ : Measure Label}
    (hj : (ξ.prod unitVolume) ⊗ₘ κ = μ)
    (hξ : ∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) (hf : Measurable F) (hs : InteriorTest ξ F) :
    (∫⁻ e, sampled ξ F e ∂μ.prod μ) = ∫⁻ q, mean ξ κ F q := by
  have hm := sampled_meas ξ hf
  have hg := average_meas κ hm
  have hi : Measurable (Function.uncurry (fun q x => jac ξ x * conditional ξ κ F q x)) :=
    ((jac_meas ξ).comp measurable_snd).mul (conditional_meas ξ κ hf)
  rw [← hj,double_sample _ _ hm]
  change (∫⁻ z, average κ (sampled ξ F) z ∂(ξ.prod unitVolume).prod (ξ.prod unitVolume)) = _
  rw [double_prod _ _ hg,show mean ξ κ F = _ from funext (fun q => mean_eq (ξ := ξ) κ q hf),
    lintegral_lintegral_swap hi.aemeasurable]
  exact lintegral_congr_ae ((square_ae hξ).mono fun _ hx => height_integral_eq κ hξ hf hs hx)

end
end BLBC.Sweep.Second
