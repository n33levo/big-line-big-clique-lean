import BLBC.Section6.Uniform

/-!
# Horizontal recovery from comparison with rational thresholds

The limit holds along arbitrary filters of labels. In particular it
holds after passage to any subsequence of the configurations.
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set
noncomputable section

variable {A : ℕ → Finset Pt} {l : CutFamily} {P : Measure Pt} {x z y r : ℝ}
  {ι : Type} {f : Filter ι} {j : ι → ℕ} {p : ι → Pt}

lemma in_strip (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hx : 0 < x) (hy : y < 1) (hr : r ∈ Ioo x y) (hj : Tendsto j f atTop)
    (hp : ∀ᶠ i in f, p i ∈ A (j i))
    (ht : Tendsto (fun i => R (A (j i)) (p i)) f (𝓝 r)) :
    ∀ᶠ i in f, X (A (j i)) (p i) ∈ Icc (abscissa (A (j i)) x) (abscissa (A (j i)) y) := by
  have hxy := hr.1.trans hr.2
  obtain ⟨ha,h₁⟩ := column_limit hn ⟨hx,hxy.trans hy⟩
  obtain ⟨hb,h₂⟩ := column_limit hn ⟨hx.trans hxy,hy⟩
  filter_upwards [hp,hj.eventually ha,hj.eventually hb,(h₁.comp hj).eventually_lt ht hr.1,
    ht.eventually_lt (h₂.comp hj) hr.2] with i h h₁' h₂' hl hu
  exact ⟨((R_strict_iff h₁' h).mp hl).le,((R_strict_iff h h₂').mp hu).le⟩

lemma dot_move (hg : 0 < gain P x z y r) (k : Param) :
    dot (direction P r) (move P x z y k) =
      gain P x z y r * linearCut k (horizontal P x z y r) :=
  dot_ratio hg k.1 k.2

lemma Respects.plots (hc : ColumnRanks P x z y) (ho : Respects A l P x z y)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hr : r ∈ Ioo x y) (htyp : Typical P r) (hg : 0 < gain P x z y r)
    (hj : Tendsto j f atTop) (hp : ∀ᶠ i in f, p i ∈ A (j i))
    (ht : Tendsto (fun i => R (A (j i)) (p i)) f (𝓝 r)) {a b : Param}
    (hab : linearCut a (horizontal P x z y r) < linearCut b (horizontal P x z y r)) :
    ∀ᶠ i in f, let s := stage (A (j i)) (l (j i)) x z y
               let u := X (A (j i)) (p i)
               s.plot u a < s.plot u b := by
  have he : dot (direction P r) (move P x z y a) < dot (direction P r) (move P x z y b) := by
    rw [dot_move hg,dot_move hg]
    exact mul_lt_mul_of_pos_left hab hg
  obtain ⟨u,v,hu,hv,hs⟩ := ho r htyp a b he
  have hval := (actual_ordinal hn hc ho).1
  filter_upwards [hp,hj.eventually hs,ht.eventually (Ioo_mem_nhds hu hv),hj.eventually hval,
    in_strip hn hc.1.1 hc.1.2.2.2 hr hj hp ht] with i hi hh hmem hvalid hstrip
  exact hvalid.vert_strict hstrip (hh _ hi hmem)

theorem recover_horizontal (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hc : ColumnRanks P x z y) (ho : Respects A l P x z y)
    (hr : r ∈ Ioo x y) (htyp : Typical P r) (hg : 0 < gain P x z y r)
    (hj : Tendsto j f atTop) (hp : ∀ᶠ i in f, p i ∈ A (j i))
    (ht : Tendsto (fun i => R (A (j i)) (p i)) f (𝓝 r)) :
    Tendsto (fun i => (stage (A (j i)) (l (j i)) x z y).horiz (X (A (j i)) (p i)))
      f (𝓝 (horizontal P x z y r)) := by
  obtain ⟨hv,hlim⟩ := actual_ordinal hn hc ho
  have hstrip := in_strip hn hc.1.1 hc.1.2.2.2 hr hj hp ht
  have hzero : ∀ v, linearCut 0 v = 0 := by simp [linearCut]
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ha
    have h := ho.plots hc hn hr htyp hg hj hp ht (a := threshold q) (b := 0)
      (by rw [hzero,linearCut_threshold]; exact sub_neg.mpr hq')
    filter_upwards [h,hstrip,hj.eventually (hlim.uniform hv (threshold q) (sub_pos.mpr hq))]
      with i hi hs hu
    have he := hu _ hs
    simp only [Stage.plot_zero] at hi
    rw [linearCut_threshold,abs_lt] at he
    linarith only [hi,he.1]
  · intro b hb
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hb
    have h := ho.plots hc hn hr htyp hg hj hp ht (a := 0) (b := threshold q)
      (by rw [hzero,linearCut_threshold]; exact sub_pos.mpr hq)
    filter_upwards [h,hstrip,hj.eventually (hlim.uniform hv (threshold q) (sub_pos.mpr hq'))]
      with i hi hs hu
    have he := hu _ hs
    simp only [Stage.plot_zero] at hi
    rw [linearCut_threshold,abs_lt] at he
    linarith only [hi,he.2]

end
end BLBC.Sweep
