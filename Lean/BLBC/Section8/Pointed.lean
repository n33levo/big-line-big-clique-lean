import BLBC.Section8.Center

/-!
# The local domain and pointed Lipschitz functions

A Lipschitz extension before rescaling lets translations act
on the whole plane. Every fixed bounded window eventually sees
only the original prefix potential.
-/
namespace BLBC.Sweep.Local
open MeasureTheory Filter Topology Metric Set
open scoped NNReal
noncomputable section

variable {Q : Set Pt} {P : Finset Pt} {A : ℕ → Finset Pt} {n : ℕ}
  {K C : ℝ≥0} {f : ℝ → ℝ} {g : C(Pt,ℝ)}

lemma extend_potential (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ i ∈ P, i ∈ square)
    (hf : LipschitzOnWith K f (Icc 0 1)) (hb : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ C) :
    ∃ g : C(Pt,ℝ), LipschitzWith (C+2*K) g ∧
      (2 ≤ P.card → EqOn (Second.potential P f) g (Second.polygon P)) := by
  by_cases hn : 2 ≤ P.card
  · have hl : LipschitzOnWith (C+2*K) (Second.potential P f) (Second.polygon P) := by
      rw [lipschitzOnWith_iff_dist_le_mul] at hf ⊢
      simp only [Real.dist_eq] at hf
      intro x h y h'
      rw [Real.dist_eq]
      push_cast
      exact Second.potential_lipschitz hx hs hn f K.coe_nonneg hf hb h h'
    obtain ⟨g,hg,he⟩ := hl.extend_real
    exact ⟨⟨g,hg.continuous⟩,hg,fun _ => he⟩
  · exact ⟨0,by simp [lipschitzWith_iff_dist_le_mul]; intros; positivity,fun h => (hn h).elim⟩

def pointed (n : ℕ) (g : C(Pt,ℝ)) (q : Pt) : C(Pt,ℝ) :=
  ⟨fun z => n * (g (atOffset n q z)-g q),by unfold atOffset; fun_prop⟩

def recenter (h : Pt) (g : C(Pt,ℝ)) : C(Pt,ℝ) :=
  ⟨fun z => g (z+h)-g h,by fun_prop⟩

lemma pointed_cont (n : ℕ) (g : C(Pt,ℝ)) : Continuous (pointed n g) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun u : Pt × Pt => (n:ℝ) * (g (atOffset n u.1 u.2)-g u.1))
  unfold atOffset
  fun_prop

lemma recenter_cont (h : Pt) : Continuous (recenter h) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_fst.eval (continuous_snd.add continuous_const)).sub
    (continuous_fst.eval continuous_const)

lemma recenter_mem (h : Pt) (hg : g ∈ anchored K) : recenter h g ∈ anchored K := by
  refine ⟨LipschitzWith.of_dist_le_mul fun a b => ?_,?_⟩
  · change dist (g (a+h)-g h) (g (b+h)-g h) ≤ _
    rw [dist_sub_right,← dist_add_right a b h]
    exact hg.1.dist_le_mul _ _
  · simp [recenter]

lemma pointed_mem (n : ℕ) (q : Pt) (hg : LipschitzWith K g) : pointed n g q ∈ anchored K := by
  refine ⟨LipschitzWith.of_dist_le_mul fun a b => ?_,by simp [pointed,atOffset]⟩
  change dist ((n:ℝ) • (g (atOffset n q a)-g q)) ((n:ℝ) • (g (atOffset n q b)-g q)) ≤ _
  rw [dist_smul₀,dist_sub_right]
  refine (mul_le_mul_of_nonneg_left (hg.dist_le_mul _ _) (norm_nonneg _)).trans ?_
  rw [atOffset,atOffset,dist_add_left,dist_smul₀,norm_inv]
  by_cases hn : n = 0
  · simp [hn,mul_nonneg (NNReal.coe_nonneg _) dist_nonneg]
  · have h : ‖(n:ℝ)‖ ≠ 0 := norm_ne_zero_iff.mpr (by positivity)
    exact le_of_eq (by field_simp)

lemma translate_pointed (n : ℕ) (g : C(Pt,ℝ)) (q h : Pt) :
    recenter h (pointed n g q) = pointed n g (atOffset n q h) := by
  ext z
  have he : atOffset n q (z+h) = atOffset n (atOffset n q h) z := by
    simp only [atOffset,smul_add]
    abel
  simp only [recenter,pointed,ContinuousMap.coe_mk,he]
  ring

lemma bounded_windows (hn : Tendsto (fun j => (A j).card) atTop atTop)
    {δ : ℝ} (hd : 0 < δ) (hin : ∀ᶠ j in atTop, cthickening δ Q ⊆ Second.polygon (A j))
    (R : ℝ) : ∀ᶠ j in atTop, ∀ q ∈ Q, ∀ z : Pt, ‖z‖ ≤ R →
      atOffset (A j).card q z ∈ Second.polygon (A j) := by
  have ht : Tendsto (fun j => R / ((A j).card:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [hin,ht.eventually (gt_mem_nhds hd)] with j hj h q hq z hz
  apply hj
  apply mem_cthickening_of_dist_le _ q _ _ hq
  rw [atOffset,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_inv,Real.norm_natCast]
  rw [div_eq_inv_mul] at h
  exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans h.le

end
end BLBC.Sweep.Local
