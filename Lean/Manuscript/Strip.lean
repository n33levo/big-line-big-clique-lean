import Manuscript.Intervals

/-! §14.2. Use three compact intervals of positive mass. Select slopes
first and the witnesses within the intervals second. -/
namespace BLBC.Sweep.Fields.Manuscript
open Classical MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000
open Layers Second ProbabilityTheory

variable {ξ : Measure ℝ} {f w : Pt → Pt} {x y u v a b c d r M : ℝ}

lemma columns_on_lines [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hw : Measurable w) (hc : ∀ᵐ u ∂ξ, Column f w u) (x : ℝ) :
    ∀ᵐ y ∂(volume : Measure ℝ), ∀ᵐ c ∂(volume : Measure ℝ), ∀ᵐ u ∂ξ,
      u ∈ Icc (0:ℝ) 1 ∧ AtHeight f w x y u c := by
  obtain ⟨v,hv⟩ := hc.exists
  obtain ⟨u,hu,hne⟩ := (hc.and (other v)).exists
  let W (p : Pt) (a : ℝ) := transverse p.2 (w (a,line p a))
  let A (p : Pt) := (W p u-W p v)/(u-v)
  let g (p : Pt) : Pt := (A p,W p u-A p*u)
  have hg : Measurable g := by unfold g A W transverse line; fun_prop
  have he : ∀ᵐ p ∂(volume : Measure Pt), p ∈ domain → g p = f p := by
    filter_upwards [hu.2,hv.2] with p h₁ h₂ hp
    have e : A p = (f p).1 := by
      unfold A W
      rw [h₁ hp,h₂ hp,div_eq_iff (sub_ne_zero.mpr hne)]
      unfold lineHeight
      ring
    unfold g
    rw [e,show W p u = _ from h₁ hp,lineHeight]
    ext <;> simp
  let good (p : Pt) (z : ℝ) := p ∈ domain → W p z = lineHeight (g p) z
  have hm : MeasurableSet {p : Pt × ℝ | good p.1 p.2} := by
    simp only [good,imp_iff_not_or,Set.ofPred_or]
    refine (measurable_fst domain_open.measurableSet).compl.union ?_
    unfold W transverse line lineHeight
    apply measurableSet_eq_fun <;> fun_prop
  have h : ∀ᵐ p ∂(volume : Measure Pt), ∀ᵐ z ∂ξ, good p z := by
    apply (Measure.ae_ae_comm (p := good) hm).mpr
    filter_upwards [hc] with z hz
    filter_upwards [he,hz.2] with p hp h' hmem
    rw [hp hmem]
    exact h' hmem
  filter_upwards [height_ae x (he.and h)] with y hy
  filter_upwards [hy] with c hc'
  filter_upwards [hc,hc'.2] with z hz h'
  refine ⟨hz.1,fun hp => ?_⟩
  have H := h' hp
  unfold W at H
  rw [hc'.1 hp,line_at] at H
  exact H

def window (u d : ℝ) := Icc (u-d) (u+d)
lemma positive_window (hu : u ∈ ξ.support) (hd : 0 < d) : 0 < ξ (window u d) :=
  (Measure.mem_support_iff_forall _).mp hu _ (Icc_mem_nhds (by linarith) (by linarith))

lemma outside (h : 2*d ≤ |u-x|) (a : ℝ) (ha : a ∈ window u d) : d ≤ |a-x| := by
  have he := abs_sub_le u a x
  have ha' : |u-a| ≤ d := abs_le.mpr ⟨by linarith [ha.2],by linarith [ha.1]⟩
  linarith

lemma separated (h : 8*d ≤ |u-v|) (hd : 0 < d)
    (a : ℝ) (ha : a ∈ window u d) (b : ℝ) (hb : b ∈ window v d) :
    3*d < |a-b| := by
  have ha' : |u-a| ≤ d := abs_le.mpr ⟨by linarith [ha.2],by linarith [ha.1]⟩
  have hb' : |v-b| ≤ d := abs_le.mpr ⟨by linarith [hb.2],by linarith [hb.1]⟩
  linarith [abs_sub_le u a v,abs_sub_le a b v, abs_sub_comm b v]

lemma two_windows [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hw : Measurable w) (hc : ∀ᵐ u ∂ξ, Column f w u)
    (hd : 0 < d) (hr : 0 < r) (hr' : 2*r ≤ 1) (hx : Column f w x)
    (hu : 0 < ξ (window u d)) (hv : 0 < ξ (window v d)) (hs : 8*d ≤ |u-v|)
    (h₁ : 2*d ≤ |u-x|) (h₂ : 2*d ≤ |v-x|)
    (h₃ : (ξ.prod unitVolume) (tail w M) < ENNReal.ofReal d * (ξ (window u d) * ENNReal.ofReal (r/4)))
    (h₄ : (ξ.prod unitVolume) (tail w M) < ENNReal.ofReal d * (ξ (window v d) * ENNReal.ofReal (r/4))) :
    let N := 2*M + 2*(2*M)/d
    BoundedAt w r (N+2*N/r) x := by
  intro N
  filter_upwards [columns_on_lines hw hc x,hx.at_height x] with y hy hy' hmem
  have haux (a b : ℝ) (hl : b-a = r) (ha : -(2*r) ≤ a) (hb : b ≤ 2*r) :
      ∃ c ∈ Ioo a b, |transverse c (w (x,y))| ≤ N := by
    obtain ⟨c,hc',⟨hh,he⟩,gu,gv⟩ := select_slope (hy.and hy') hr hl
      (lost_small (y := y) hw measurableSet_Icc hu hd (outside h₁) h₃)
      (lost_small (y := y) hw measurableSet_Icc hv hd (outside h₂) h₄)
    obtain ⟨i,hi,hi',ei,gi⟩ := recover gu hh
    obtain ⟨j,hj,hj',ej,gj⟩ := recover gv hh
    have hcr := abs_le.mpr ⟨ha.trans hc'.1.le,hc'.2.le.trans hb⟩
    have hp := in_domain hx.1 hmem hr hcr
    have e := he hp
    simp only [sub_self,mul_zero,add_zero] at e
    refine ⟨c,hc',?_⟩
    rw [e]
    exact target_bound _ hd (by linarith [separated hs hd i hi j hj] : d ≤ |i-j|) (sub_unit hx.1 hi')
      (witness_value hi' ei hp (hcr.trans hr') gi)
      (witness_value hj' ej hp (hcr.trans hr') gj)
  obtain ⟨a,ha,hA⟩ := haux r (2*r) (by ring) (by linarith) le_rfl
  obtain ⟨b,hb,hB⟩ := haux (-(2*r)) (-r) (by ring) le_rfl (by linarith)
  have hs' : r ≤ |a-b| := (show r ≤ a-b by linarith [ha.1,hb.2]).trans (le_abs_self _)
  exact velocity_bound hr hs' (abs_le.mpr ⟨by linarith [ha.1],ha.2.le.trans hr'⟩) hA hB

theorem strip_bound [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hw : Measurable w) (hc : ∀ᵐ x ∂ξ, Column f w x) (hr : 0 < r) (hr' : 2*r ≤ 1) :
    ∃ M : ℝ, ∀ x, Column f w x → BoundedAt w r M x := by
  obtain ⟨u,v,t,e,hu,hv,ht,he,huv,hut,hvt⟩ := witnesses (Measure.support_mem_ae (μ := ξ))
  let d := e/4
  have hd : 0 < d := by unfold d; positivity
  have h (z : ℝ) (hz : z ∈ ξ.support) := positive_window hz hd
  have small (z : ℝ) (hz : z ∈ ξ.support) := global_tail (ξ := ξ) hw
    (show 0 < ENNReal.ofReal d * (ξ (window z d) * ENNReal.ofReal (r/4)) from
      pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr hd).ne' (mul_ne_zero
        (h z hz).ne' (ENNReal.ofReal_pos.mpr (show 0 < r/4 by positivity)).ne')))
  obtain ⟨n,h₁,h₂,h₃⟩ := ((small u hu).and ((small v hv).and (small t ht))).exists
  let N := 2*(n:ℝ) + 2*(2*n)/d
  refine ⟨N+2*N/r,?_⟩
  intro x hx
  by_cases hux : 2*d ≤ |u-x|
  · by_cases hvx : 2*d ≤ |v-x|
    · exact two_windows hw hc hd hr hr' hx (h u hu) (h v hv) (by unfold d; linarith) hux hvx h₁ h₂
    exact two_windows hw hc hd hr hr' hx (h u hu) (h t ht) (by unfold d; linarith) hux
      (far_away (by unfold d; linarith) hvx) h₁ h₃
  exact two_windows hw hc hd hr hr' hx (h v hv) (h t ht) (by unfold d; linarith)
    (far_away (by unfold d; linarith) hux) (far_away (by unfold d; linarith) hux) h₂ h₃

end
end BLBC.Sweep.Fields.Manuscript
