import Proof.Strip

/-! Proposition 14.3 on pp. 31–32. The bounded representative obtained
from Lemma 14.2 is used throughout the argument, including the passage
to the L² limit on every inner strip. -/
namespace BLBC.Sweep.Fields.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Second BLBC.Sweep.Fields.Manuscript BLBC.Sweep.Fields.Paper
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 3600

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {f w : Pt → Pt} {n : ℕ} {a c : ℝ}

theorem orthogonal_convolution (hf : Measurable f) (hw : Measurable w)
    (hc : ∀ᵐ x ∂ξ, Column f w x) (control : OnStrips w) (ha : a ∈ inner n) :
    ∀ᵐ c ∂(volume : Measure ℝ), c ∈ slopes n →
      ∀ h : ℝ → ℝ, Integrable h ξ → (∫ x, h x ∂ξ) = 0 → (∫ x, h x*x ∂ξ) = 0 →
        (∫ x, h x * moving w n x a c ∂ξ) = 0 := by
  filter_upwards [simultaneous_slices hf hw hc] with c sc hd h hh h₀ h₁
  have hs := (ready hw hc control).and sc
  obtain ⟨u,hu,su⟩ := hs.exists
  obtain ⟨v,⟨hv,sv⟩,hne⟩ := (hs.and (other u)).exists
  let T := fun x => testing w n x a c
  let U := fun t => intercept u v (T u t) (T v t)
  let V := fun t => gradient u v (T u t) (T v t)
  have iu : Integrable (T u) := hu.testing_int _ _ _
  have iv : Integrable (T v) := hv.testing_int _ _ _
  have hU : Integrable U := ((iu.const_mul v).sub (iv.const_mul u)).div_const _
  have hV : Integrable V := (iv.sub iu).div_const _
  have hX : Integrable (fun x => h x*x) ξ := by
    apply hh.norm.mono' (hh.aestronglyMeasurable.mul measurable_id.aestronglyMeasurable)
    filter_upwards [hc] with x h'
    change ‖h x*x‖ ≤ ‖h x‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_unit h'.1)
  rw [← integral_test_zero hh hX h₀ h₁ hU hV]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [← hx.1.integral_test,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [test_eq hx.1.1.1 ha hd hx.2,test_eq hu.1.1 ha hd su,
      test_eq hv.1.1 ha hd sv] with t ex eu ev
  change h x * T x t = h x * U t + _ * V t
  have e : (v-u)*T x t = (v-x)*T u t + (x-u)*T v t := by
    unfold T
    rw [ex,eu,ev]
    unfold lineHeight
    ring
  have h' : T x t = U t + x * V t :=
    interpolate (G := fun z k => T z k) hne.symm (c := t) e
  rw [h']
  ring

omit [NullSingletonClass ξ] in
theorem smoothed_L2 (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) (control : OnStrips w) (n : ℕ) (a c : ℝ) :
    MemLp (fun x => moving w n x a c) 2 ξ := by
  obtain ⟨M,hM⟩ := control n
  let B := max M 0
  have hp : 0 ≤ B := le_max_right _ _
  refine MemLp.of_bound (smoothed_meas hw n a c).aestronglyMeasurable (B+‖c‖*B) ?_
  filter_upwards [hc] with x hx
  let y := a+c*x
  have hb : ‖smooth w n x y‖ ≤ B := by
    rw [smooth_eq]
    refine (norm_integral_le_of_norm_le ((bump n).integrable_normed.mul_const B) ?_).trans ?_
    · filter_upwards with t
      have h : ‖trunc w n x (y-t)‖ ≤ B := by
        by_cases h : y-t ∈ Strip (radius n)
        · rw [trunc,indicator_of_mem h]
          exact (hM x _ h).trans (le_max_left M _)
        · rw [trunc,indicator_of_notMem h,norm_zero]; exact hp
      have hw' : 0 ≤ weight n t := (bump n).nonneg_normed t
      rw [term,norm_smul,Real.norm_eq_abs,abs_of_nonneg hw']
      exact mul_le_mul_of_nonneg_left h hw'
    · rw [integral_mul_const,ContDiffBump.integral_normed,one_mul]
  rw [Prod.norm_def,max_le_iff] at hb
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact add_le_add hb.2 (mul_le_mul_of_nonneg_left hb.1 (norm_nonneg _))

theorem ae_span (hf : Measurable f) (hw : Measurable w)
    (hc : ∀ᵐ x ∂ξ, Column f w x) (control : OnStrips w) (ha : a ∈ inner n) :
    ∀ᵐ c ∂(volume : Measure ℝ), c ∈ slopes n →
      ∃ p, ∀ᵐ x ∂ξ, moving w n x a c = line p x := by
  filter_upwards [AsWritten.orthogonal_convolution hf hw hc control ha] with c h hd
  exact project (hc.mono fun _ h => h.1) (AsWritten.smoothed_L2 hw hc control n a c) (h hd)

lemma common (hf : Measurable f) (hw : Measurable w)
    (hc : ∀ᵐ x ∂ξ, Column f w x) (control : OnStrips w) (n : ℕ) :
    ∃ S : Set ℝ, (∀ᵐ x ∂ξ, x ∈ S) ∧ (∀ x ∈ S, Ready f w x) ∧
      Respects S n (firstPart w n) (secondPart w n) := by
  let T := fun (x : ℝ) (z : Pt) => moving w n x z.1 z.2
  have ht (t : ℝ) (h : Ready f w t) : Continuous (T t) := by
    have hg := (h.smooth n).continuous.comp
      (show Continuous (fun z : Pt => z.1+z.2*t) by fun_prop)
    exact hg.snd.sub (continuous_snd.mul hg.fst)
  obtain ⟨S,hS,hr,he⟩ := full_set T (R := {x | Ready f w x}) (ready hw hc control)
    ht (extend_parameters (n := n) fun a ha => AsWritten.ae_span hf hw hc control ha)
  refine ⟨S,hS,fun _ hx => hr hx,⟨?_,?_⟩⟩
  · exact fun x hx => ⟨(Ready.smooth (hr hx) n).fst,(Ready.smooth (hr hx) n).snd⟩
  · intro u hu v hv x hx a ha c hd
    exact he u hu v hv x hx (a,c) ⟨ha,hd⟩

theorem smooth_span (hf : Measurable f) (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) (control : OnStrips w) (n : ℕ) :
    ∃ (F : Pt → Hilbert ξ) (p : Pt → Pt), ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ p ∧
      ∀ z : Pt, z.1 ∈ inner n → z.2 ∈ slopes n →
        inverse ξ (moments ξ (F z)) = p z ∧
        ∀ᵐ x ∂ξ, F z x = moving w n x z.1 z.2 ∧ F z x = line (p z) x := by
  obtain ⟨S,hS,hr,hs⟩ := AsWritten.common hf hw hc control n
  have hu := hc.mono fun x hx => hx.1
  obtain ⟨v,hv⟩ := hS.exists
  obtain ⟨u,hU,hne⟩ := (hS.and (other v)).exists
  have hb : MemLp (fun x : ℝ => x) 2 ξ := MemLp.of_bound measurable_id.aestronglyMeasurable 1
    (hu.mono fun x hx => (Real.norm_eq_abs x).trans_le (abs_unit hx))
  let A := Lp.const 2 ξ (1:ℝ)
  let B := hb.toLp _
  have hA : ∀ᵐ x ∂ξ, A x = 1 := Lp.coeFn_const _ _ _
  have hB : ∀ᵐ x ∂ξ, B x = x := hb.coeFn_toLp
  let g := fun (x : ℝ) (z : Pt) => moving w n x z.1 z.2
  have sm (x : ℝ) (hx : Ready f w x) : ContDiff ℝ ∞ (g x) := by
    have hg := (hx.smooth n).comp (show ContDiff ℝ ∞ (fun z : Pt => z.1+z.2*x) by fun_prop)
    exact hg.snd.sub (contDiff_snd.mul hg.fst)
  let p : Pt → Pt := fun z => (intercept u v (g u z) (g v z), gradient u v (g u z) (g v z))
  have hp : ContDiff ℝ ∞ p :=
    (((contDiff_const.mul (sm u (hr u hU))).sub (contDiff_const.mul (sm v (hr v hv)))).div_const _).prodMk
      (((sm v (hr v hv)).sub (sm u (hr u hU))).div_const _)
  let F : Pt → Hilbert ξ := fun z => (p z).1 • A + (p z).2 • B
  have hF : ContDiff ℝ ∞ F := (hp.fst.smul contDiff_const).add (hp.snd.smul contDiff_const)
  refine ⟨F,p,hF,hp,fun z ha hd => ?_⟩
  have he : ∀ᵐ x ∂ξ, F z x = line (p z) x := by
    filter_upwards [hA,hB,Lp.coeFn_add ((p z).1 • A) ((p z).2 • B),
      Lp.coeFn_smul (p z).1 A,Lp.coeFn_smul (p z).2 B] with x h₁ h₂ h₃ h₄ h₅
    unfold F
    rw [h₃,Pi.add_apply,h₄,h₅,Pi.smul_apply,Pi.smul_apply,h₁,h₂,smul_eq_mul,
      smul_eq_mul,mul_one]
    rfl
  refine ⟨gram_recovery hu he,?_⟩
  filter_upwards [he,hS] with x hx h
  refine ⟨hx.trans ?_,hx⟩
  rw [line,mul_comm _ x]
  exact (interpolate hne (hs.2 u hU v hv x h _ ha _ hd)).symm

theorem four (hf : Measurable f) (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) (control : OnStrips w)
    (ha : a ∈ inner n) :
    let U := firstPart w n
    let V := secondPart w n
    atZero ξ (J0 U V a) ∧ atZero ξ (J1 U V a) ∧ atZero ξ (J2 U V a) ∧ atZero ξ (J3 U V a) := by
  let U := firstPart w n
  let V := secondPart w n
  have hS : ∀ᵐ x ∂ξ, Smooth (U x) ∧ Smooth (V x) :=
    (ready hw hc control).mono fun x hx => ⟨(hx.smooth n).fst,(hx.smooth n).snd⟩
  obtain ⟨T,p,hT,_,ht⟩ := AsWritten.smooth_span hf hw hc control n
  have hb : MemLp (fun x : ℝ => x) 2 ξ := MemLp.of_bound measurable_id.aestronglyMeasurable 1
    (hc.mono fun x h => (Real.norm_eq_abs x).trans_le (abs_unit h.1))
  let A := Lp.const 2 ξ (1:ℝ)
  let B := hb.toLp _
  have hr := inject_rep (A := A) (B := B) (Lp.coeFn_const _ _ _) hb.coeFn_toLp
  let E := LinearMap.range (inject A B)
  have he : IsClosed (E : Set (Hilbert ξ)) := E.isClosed_of_finiteDimensional
  let F := fun c => T (a,c)
  have hF : ContDiff ℝ ∞ F := hT.comp (contDiff_const.prodMk contDiff_id)
  have h₀ (c) (hd : c ∈ slopes n) : F c ∈ E ∧ ∀ᵐ x ∂ξ, F c x = J0 U V a x c := by
    have hh := (ht (a,c) ha hd).2
    refine ⟨⟨p (a,c),Lp.ext ?_⟩,hh.mono fun _ h => h.1⟩
    filter_upwards [hr (p (a,c)),hh] with x hx h using hx.trans h.2.symm
  have h₁ := strong_derivative (H := J1 U V a) he hF h₀
    (hS.mono fun x h => first_d h.1 h.2 a)
  have hd := (contDiff_infty_iff_deriv.mp hF).2
  have h₂ := strong_derivative (H := J2 U V a) he hd h₁
    (hS.mono fun x h => second_d h.1 h.2 a)
  have h₃ := strong_derivative (H := J3 U V a) he (contDiff_infty_iff_deriv.mp hd).2 h₂
    (hS.mono fun x h => third_d h.1 h.2 a)
  have hz {G : Row} {X : Hilbert ξ} (h : X ∈ E ∧ ∀ᵐ x ∂ξ, X x = G x 0) : atZero ξ G := by
    obtain ⟨⟨q,rfl⟩,h⟩ := h
    refine ⟨q,?_⟩
    filter_upwards [h,hr q] with x hx hy using hx.symm.trans hy
  exact ⟨hz (h₀ 0 (in_slopes n)),hz (h₁ 0 (in_slopes n)),hz (h₂ 0 (in_slopes n)),
    hz (h₃ 0 (in_slopes n))⟩

theorem simultaneous (hf : Measurable f) (hw : Measurable w)
    (hc : ∀ᵐ x ∂ξ, Column f w x) (control : OnStrips w) (n : ℕ) :
    ∃ S : Set ℝ, (∀ᵐ x ∂ξ, x ∈ S) ∧
      (∀ x ∈ S, Smooth (firstPart w n x) ∧ Smooth (secondPart w n x)) ∧
      equations S n (firstPart w n) (secondPart w n) := by
  let U := firstPart w n
  let V := secondPart w n
  let R := {x | Smooth (U x) ∧ Smooth (V x)}
  have hR : ∀ᵐ x ∂ξ, x ∈ R :=
    (ready hw hc control).mono fun x hx => ⟨(hx.smooth n).fst,(hx.smooth n).snd⟩
  have h (a) (ha : a ∈ inner n) := AsWritten.four hf hw hc control ha
  obtain ⟨S₀,h₀,e₀⟩ := one_equation hR (n := n) (J := J0 U V)
    (fun a ha => (h a ha).1) (fun x hx => by
      simp only [J0,zero_mul,add_zero,sub_zero]; exact hx.2.continuous)
  obtain ⟨S₁,h₁,e₁⟩ := one_equation hR (n := n) (J := J1 U V)
    (fun a ha => (h a ha).2.1) (fun x hx => by
      simp only [J1,zero_mul,add_zero,sub_zero]
      exact (continuous_const.mul (smooth_deriv hx.2).continuous).sub hx.1.continuous)
  obtain ⟨S₂,h₂,e₂⟩ := one_equation hR (n := n) (J := J2 U V)
    (fun a ha => (h a ha).2.2.1) (fun x hx => by
      simp only [J2,zero_mul,add_zero,sub_zero]
      exact (continuous_const.mul (smooth_deriv (smooth_deriv hx.2)).continuous).sub
        (continuous_const.mul (smooth_deriv hx.1).continuous))
  obtain ⟨S₃,h₃,e₃⟩ := one_equation hR (n := n) (J := J3 U V)
    (fun a ha => (h a ha).2.2.2) (fun x hx => by
      simp only [J3,zero_mul,add_zero,sub_zero]
      exact (continuous_const.mul (smooth_deriv (smooth_deriv (smooth_deriv hx.2))).continuous).sub
        (continuous_const.mul (smooth_deriv (smooth_deriv hx.1)).continuous))
  let S := R ∩ (S₀ ∩ (S₁ ∩ (S₂ ∩ S₃)))
  exact ⟨S,hR.and (h₀.and (h₁.and (h₂.and h₃))),fun _ hx => hx.1,
    e₀.mono (fun _ hx => hx.2.1),e₁.mono (fun _ hx => hx.2.2.1),
    e₂.mono (fun _ hx => hx.2.2.2.1),e₃.mono (fun _ hx => hx.2.2.2.2)⟩

theorem smoothed_projective (hf : Measurable f) (hw : Measurable w)
    (hc : ∀ᵐ x ∂ξ, Column f w x) (control : OnStrips w) (n : ℕ) :
    ∃ M, ∀ᵐ x ∂ξ, ∀ y ∈ inner n, smooth w n x y = asField M (x,y) := by
  obtain ⟨S,hS,hr,hj⟩ := AsWritten.simultaneous hf hw hc control n
  obtain ⟨v,hv⟩ := hS.exists
  obtain ⟨u,hu,hne⟩ := (hS.and (other v)).exists
  obtain ⟨P,Q,R,T,h⟩ := shape hr hj hu hv hne
  obtain ⟨M,hM⟩ := projective_on_inner h
    (Paper.coefficient_identities hr hj (typical_infinite hS) hu hv hne h)
  exact ⟨M,hS.mono fun x hx => hM x hx⟩

open Layers ProbabilityTheory

theorem field_on_inner
    (hf : Measurable f) (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) (control : OnStrips w) (k : ℕ) :
    ∃ M, ∀ᵐ x ∂ξ, ∀ᵐ y ∂(volume : Measure ℝ), y ∈ inner k → w (x,y) = asField M (x,y) := by
  choose A hA using AsWritten.smoothed_projective hf hw hc control
  have he := ae_all_iff.mpr hA
  obtain ⟨M,hM⟩ := control k
  let μ := ξ.prod (volume.restrict (inner k))
  have sub : (volume.restrict (inner k) : Measure ℝ) ≤ unitVolume :=
    Measure.restrict_mono (fun _ h => inner_unit h) le_rfl
  let : IsFiniteMeasure (volume.restrict (inner k) : Measure ℝ) :=
    ⟨(sub univ).trans_lt (measure_lt_top _ _)⟩
  have hμ : ∀ᵐ z ∂μ, z ∈ square := by
    apply (Measure.ae_prod_iff_ae_ae square_compact.measurableSet).mpr
    filter_upwards [hc] with x hx
    filter_upwards [ae_restrict_mem (μ := volume) (s := inner k) measurableSet_Ioo] with y hy
    exact ⟨hx.1,inner_unit hy⟩
  have hb : ∀ᵐ z ∂μ, ‖w z‖ ≤ max M 0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hw.norm measurable_const)).mpr
    filter_upwards [hc] with x hx
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards with y h
    exact (hM x _ (inner_sub h)).trans (le_max_left _ _)
  let B := fun n => A (n+k)
  have ha (n : ℕ) : ∀ᵐ z ∂μ, ‖asField (B n) z‖ ≤ max M 0 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_le (field_cont (B n)).measurable.norm measurable_const)).mpr
    filter_upwards [ready hw hc control,he] with x hx hex
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards with y hy
    dsimp only [B]
    rw [← hex _ _ (inner_increasing (Nat.le_add_left k n) hy)]
    exact smooth_bound (M := max M 0) (.of_forall fun y h => (hM x y h).trans (le_max_left M 0)) hy (Nat.le_add_left k n)
  have ht : ∀ᵐ z ∂μ, Tendsto (fun n => asField (B n) z - w z) atTop (𝓝 0) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto (𝓝 (0:Pt))
      (f := fun n z => asField (B n) z - w z)
      (fun n => (field_cont (B n)).measurable.sub hw))).mpr
    filter_upwards [ready hw hc control,he] with x hx hex
    filter_upwards [ae_mono sub hx.converges,ae_restrict_mem (μ := volume) (s := inner k)
      measurableSet_Ioo] with y hy h
    have hh := (hy.comp (tendsto_add_atTop_nat k)).sub_const (w (x,y))
    rw [sub_self] at hh
    apply hh.congr'
    exact Eventually.of_forall fun n => congrArg (· - w (x,y))
      (hex _ y (inner_increasing (Nat.le_add_left k n) h))
  obtain ⟨N,hN⟩ := closed_L2 μ hμ hw B _ ha hb ht
  refine ⟨N,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hN] with x hx
  exact (ae_restrict_iff' measurableSet_Ioo).mp hx

theorem global_field
    (hf : Measurable f) (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) (control : OnStrips w) :
    ∃ M, ∀ᵐ z ∂ξ.prod unitVolume, w z = asField M z := by
  choose A hA using AsWritten.field_on_inner hf hw hc control
  have he (k : ℕ) : asField (A k) = asField (A 0) := by
    apply unique_fields (ξ := ξ)
    filter_upwards [hA k,hA 0] with x hk h₀
    filter_upwards [hk,h₀] with y hy h₀' h
    exact (hy (inner_increasing (Nat.zero_le k) h)).symm.trans (h₀' h)
  refine ⟨A 0,(Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun hw (field_cont (A 0)).measurable)).mpr ?_⟩
  filter_upwards [ae_all_iff.mpr hA] with x hx
  rw [unitVolume,← Measure.restrict_congr_set Ioo_ae_eq_Icc,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_all_iff.mpr hx] with y hy h
  obtain ⟨k,hk⟩ := (eventually_inner h).exists
  exact (hy k hk).trans (congrFun (he k) (x,y))

end
end BLBC.Sweep.Fields.AsWritten

namespace BLBC.AsWritten
open MeasureTheory Set Sweep Sweep.Second Sweep.Fields Submission

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {w : Pt → Pt}

omit [NullSingletonClass ξ] in
private theorem columns (hx : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hw : Measurable w)
    (h : eq_14_1 ξ w) : ∃ f, Measurable f ∧ ∀ᵐ x ∂ξ, Column f w x := by
  obtain ⟨α,β,hα,hβ,he⟩ := h
  let f : Pt → Pt := fun p => (β p,α p)
  let good := fun (p : Pt) (x : ℝ) => p ∈ domain →
    transverse p.2 (w (x,line p x)) = lineHeight (f p) x
  have hmeas : MeasurableSet {z : Pt × ℝ | good z.1 z.2} := by
    have ha : MeasurableSet {z : Pt × ℝ |
        transverse z.1.2 (w (z.2,line z.1 z.2)) = lineHeight (f z.1) z.2} := by
      simp only [transverse, line, lineHeight, f]
      apply measurableSet_eq_fun <;> fun_prop
    simp only [good, imp_iff_not_or, Set.ofPred_or]
    exact (measurable_fst domain_open.measurableSet).compl.union ha
  have ha : ∀ᵐ p ∂(volume : Measure Pt), ∀ᵐ x ∂ξ, good p x := by
    filter_upwards [(ae_restrict_iff' domain_open.measurableSet).mp he] with p hp
    by_cases hd : p ∈ domain
    · filter_upwards [hp hd] with x h
      exact fun _ => h.trans (add_comm _ _)
    · exact ae_of_all _ fun _ h => (hd h).elim
  refine ⟨f,hβ.prodMk hα,?_⟩
  filter_upwards [hx,(Measure.ae_ae_comm (p := good) hmeas).mp ha] with x h₁ h₂
  exact ⟨h₁,h₂⟩

/-- Proposition 14.3, with one global set of the eight coefficients in (3.2). -/
theorem proposition_14_3 (hx : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hw : Measurable w)
    (h : eq_14_1 ξ w) :
    ∃ d₁ d₂ a₁₁ a₁₂ a₂₁ a₂₂ e₁ e₂ : ℝ,
      ∀ᵐ z ∂ξ.prod (volume.restrict (Icc (0:ℝ) 1)),
        w z = projField d₁ d₂ a₁₁ a₁₂ a₂₁ a₂₂ e₁ e₂ z := by
  obtain ⟨f,hf,hc⟩ := columns hx hw h
  obtain ⟨W,hW,hb,hc',he⟩ := Fields.AsWritten.representative hx hw h hc
  obtain ⟨B,hB⟩ := Fields.AsWritten.global_field hf hW hc' hb
  refine ⟨B 0 2,B 1 2,B 0 0-B 2 2,B 0 1,B 1 0,B 1 1-B 2 2,-B 2 0,-B 2 1,?_⟩
  filter_upwards [he,hB] with z h₀ hz
  rw [h₀,hz]
  change affineVelocity z (B.mulVec (hom z)) = _
  ext <;> simp [affineVelocity,projField,hom,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

end BLBC.AsWritten
