import BLBC.Section7.CutLimit

/-!
# Prefix vertices at the joining lines of converging pairs
-/
namespace BLBC.Sweep.Second
open MeasureTheory Filter Topology Set Finset BoundedContinuousFunction
noncomputable section

variable {A : ℕ → Finset Pt} {ξ : Measure ℝ} [IsProbabilityMeasure ξ]
  {ν : ProbabilityMeasure Pt} {p : Pt} {u : ℕ → Pt}

theorem vertex_limit (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (ha : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν)) (ht : Tendsto u atTop (𝓝 p)) :
    Tendsto (fun n => vertex (A n) (u n)) atTop (𝓝 (Φ ξ p)) := by
  have h₁ := prefix_limit he hn ha ht (const ℝ 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
  have h₂ := prefix_limit he hn ha ht clip clip_mem
  have hx : (∫ x, clip x * clip (line p x) ∂ξ) = ∫ x, x * clip (line p x) ∂ξ :=
    integral_congr_ae (hξ.mono fun _ h => by simp only [clip_eq h])
  have hc (x : ℝ) : const ℝ (1:ℝ) x = 1 := rfl
  simp only [hc,one_mul] at h₁
  rw [hx] at h₂
  exact h₁.prodMk_nhds h₂

lemma vertex_meas (P : Finset Pt) : Measurable (vertex P) := by
  have hm (f : ℝ →ᵇ ℝ) : Measurable (prefixSum P · f) := by
    apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro z _
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_lt measurable_const (by unfold line; fun_prop)
  exact (hm _).prodMk (hm _)

lemma Φ_meas : Measurable (Φ ξ) := by
  have h : Continuous (Function.uncurry (fun p x => clip (line p x))) :=
    clip.continuous.comp (show Continuous (fun u : Pt × ℝ => line u.1 u.2) by unfold line; fun_prop)
  have h' : Continuous (Function.uncurry (fun p x => x * clip (line p x))) :=
    continuous_snd.mul h
  exact h.stronglyMeasurable.integral_prod_right.measurable.prodMk
    h'.stronglyMeasurable.integral_prod_right.measurable

abbrev Label := Pt × Pt
abbrev Endpoints := Label × Label
abbrev EndMark := ℝ × Pt
abbrev PairData := Pt × EndMark × EndMark

def joinLine (i j : Pt) : Pt :=
  let m := (j.2-i.2)/(j.1-i.1)
  (i.2 - m*i.1,m)

def joinParam (e : Endpoints) := joinLine e.1.1 e.2.1
def endMark (e : Label) : EndMark := (e.1.1,e.2)
def dataAt (q : Pt) (e : Endpoints) : PairData := (q,endMark e.1,endMark e.2)
def finiteData (P : Finset Pt) (e : Endpoints) := dataAt (vertex P (joinParam e)) e
def limitData (ξ : Measure ℝ) (e : Endpoints) := dataAt (Φ ξ (joinParam e)) e

lemma joinParam_meas : Measurable joinParam := by unfold joinParam joinLine; fun_prop

lemma joinParam_cont {e : Endpoints} (h : e.1.1.1 ≠ e.2.1.1) : ContinuousAt joinParam e := by
  have hne : e.2.1.1-e.1.1.1 ≠ 0 := sub_ne_zero.mpr h.symm
  unfold joinParam joinLine
  fun_prop (disch := exact hne)

lemma endMark_cont : Continuous endMark := by unfold endMark; fun_prop

lemma finiteData_meas (P : Finset Pt) : Measurable (finiteData P) :=
  ((vertex_meas P).comp joinParam_meas).prodMk
    ((endMark_cont.measurable.comp measurable_fst).prodMk
      (endMark_cont.measurable.comp measurable_snd))

lemma limitData_meas : Measurable (limitData ξ) :=
  (Φ_meas.comp joinParam_meas).prodMk
    ((endMark_cont.measurable.comp measurable_fst).prodMk
      (endMark_cont.measurable.comp measurable_snd))

theorem data_limit (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (ha : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν)) {e : Endpoints}
    (hne : e.1.1.1 ≠ e.2.1.1) :
    Tendsto (fun z : ℕ × Endpoints => finiteData (A z.1) z.2) (atTop ×ˢ 𝓝 e)
      (𝓝 (limitData ξ e)) := by
  apply tendsto_of_seq_tendsto
  intro v hv
  have h₁ := vertex_limit he hξ (A := A ∘ (fun n => (v n).1)) (hn.comp hv.fst)
    (ha.comp hv.fst) ((joinParam_cont hne).tendsto.comp hv.snd)
  exact h₁.prodMk_nhds (((endMark_cont.tendsto _).comp hv.snd.fst_nhds).prodMk_nhds
    ((endMark_cont.tendsto _).comp hv.snd.snd_nhds))

end
end BLBC.Sweep.Second
