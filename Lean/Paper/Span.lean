import Paper.Projection

/-! The orthogonal test gives membership for almost every slope. Work
on a countable dense subset of the parameter strip to obtain common
representatives. Continuity extends the resulting L² function. -/
namespace BLBC.Sweep.Fields.Paper
open Classical MeasureTheory Filter Topology Set Metric Second Manuscript
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 430000
set_option synthInstance.maxSize 3200
variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {f w : Pt → Pt} {n : ℕ} {a c : ℝ}


def strip (n : ℕ) := inner n ×ˢ slopes n

lemma extend_parameters {S : Set Pt}
    (h : ∀ a ∈ inner n, ∀ᵐ c ∂(volume : Measure ℝ), c ∈ slopes n → (a,c) ∈ S) :
    strip n ⊆ closure S := by
  rintro ⟨a,c⟩ ⟨ha,hc⟩
  apply _root_.mem_closure_iff.mpr
  intro V hv hp
  let U := (fun t => (a,t)) ⁻¹' V ∩ slopes n
  have hu : IsOpen U := (hv.preimage (continuous_const.prodMk continuous_id)).inter isOpen_Ioo
  obtain ⟨d,he,⟨hv',hd⟩⟩ := (Measure.dense_of_ae (h a ha)).exists_mem_open hu
    (show U.Nonempty from ⟨c,hp,hc⟩)
  exact ⟨(a,d),hv',he hd⟩

omit [NullSingletonClass ξ] [IsProbabilityMeasure ξ] in
lemma full_set {R : Set ℝ} (T : ℝ → Pt → ℝ) (hR : ∀ᵐ x ∂ξ, x ∈ R)
    (hc : ∀ t ∈ R, Continuous (T t))
    (ht : strip n ⊆ closure {z : Pt | ∃ p, ∀ᵐ x ∂ξ, T x z = line p x}) :
    ∃ S : Set ℝ, (∀ᵐ x ∂ξ, x ∈ S) ∧ S ⊆ R ∧
      ∀ u ∈ S, ∀ v ∈ S, ∀ x ∈ S, ∀ z ∈ strip n,
        (v-u)*T x z = (v-x)*T u z + (x-u)*T v z := by
  let Z := {z : Pt | ∃ p, ∀ᵐ x ∂ξ, T x z = line p x}
  have hd : strip n ⊆ closure Z := ht
  obtain ⟨D,hD,hsub,hcl⟩ := TopologicalSpace.exists_countable_dense_subset Z
  have hd' : strip n ⊆ closure D := hd.trans (closure_minimal hcl isClosed_closure)
  have h (z : Pt) (hz : z ∈ D) : ∃ p, ∀ᵐ x ∂ξ, T x z = line p x := hsub hz
  choose! p hp using h
  let S := {x | x ∈ R ∧ ∀ z ∈ D, T x z = line (p z) x}
  have hS : ∀ᵐ x ∂ξ, x ∈ S := by
    filter_upwards [hR,(ae_ball_iff hD (p := fun x z _ => T x z = line (p z) x)).mpr hp] with x hx hh
    exact ⟨hx,hh⟩
  refine ⟨S,hS,fun _ hx => hx.1,?_⟩
  intro u hu v hv x hx z hz
  let L := fun z => (v-u)*T x z
  let R := fun z => (v-x)*T u z + (x-u)*T v z
  have he : EqOn L R D := by
    intro z hz
    unfold L R
    rw [hx.2 z hz,hu.2 z hz,hv.2 z hz]
    unfold line
    ring
  have hl : Continuous L := continuous_const.mul (hc x hx.1)
  have hr : Continuous R := (continuous_const.mul (hc u hu.1)).add (continuous_const.mul (hc v hv.1))
  exact he.closure hl hr (hd' hz)

lemma common (hf : Measurable f) (hw : Measurable w)
    (hc : ∀ᵐ x ∂ξ, Column f w x) (n : ℕ) :
    ∃ S : Set ℝ, (∀ᵐ x ∂ξ, x ∈ S) ∧ (∀ x ∈ S, Ready f w x) ∧
      Respects S n (firstPart w n) (secondPart w n) := by
  let T := fun (x : ℝ) (z : Pt) => moving w n x z.1 z.2
  have ht (t : ℝ) (h : Ready f w t) : Continuous (T t) := by
    have hg := (h.smooth n).continuous.comp
      (show Continuous (fun z : Pt => z.1+z.2*t) by fun_prop)
    exact hg.snd.sub (continuous_snd.mul hg.fst)
  obtain ⟨S,hS,hr,he⟩ := full_set T (R := {x | Ready f w x}) (Manuscript.ready_ae hw hc)
    ht (extend_parameters (n := n) fun a ha => ae_span hf hw hc ha)
  refine ⟨S,hS,fun _ hx => hr hx,⟨?_,?_⟩⟩
  · exact fun x hx => ⟨(Ready.smooth (hr hx) n).fst,(Ready.smooth (hr hx) n).snd⟩
  · intro u hu v hv x hx a ha c hd
    exact he u hu v hv x hx (a,c) ⟨ha,hd⟩

theorem smooth_span (hf : Measurable f) (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) (n : ℕ) :
    ∃ (F : Pt → Hilbert ξ) (p : Pt → Pt), ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ p ∧
      ∀ z : Pt, z.1 ∈ inner n → z.2 ∈ slopes n →
        inverse ξ (moments ξ (F z)) = p z ∧
        ∀ᵐ x ∂ξ, F z x = moving w n x z.1 z.2 ∧ F z x = line (p z) x := by
  obtain ⟨S,hS,hr,hs⟩ := common hf hw hc n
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


end
end BLBC.Sweep.Fields.Paper
