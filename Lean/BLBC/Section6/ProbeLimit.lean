import BLBC.Section6.Detect
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Recovering masses of closed continuity sets from probe tests
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Metric Set BoundedContinuousFunction
noncomputable section

lemma probe_between {K V : Set ℝ} (hk : IsCompact K) (hne : K.Nonempty)
    (hv : IsOpen V) (hs : K ⊆ V) :
    ∃ i, ind K ≤ ⇑(probe i) ∧ ⇑(probe i) ≤ ind V ∧ Function.support (⇑(probe i)) ⊆ V := by
  obtain ⟨δ,hd,hδ⟩ := hk.exists_thickening_subset_open hv hs
  have hlim : Tendsto (fun n : ℕ => 3 / (n+1:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  obtain ⟨n,hn⟩ := (hlim.eventually_lt_const hd).exists
  obtain ⟨s,h₁,h₂⟩ := probe_cover hk hne n
  have h := h₂.trans ((thickening_mono hn.le _).trans hδ)
  refine ⟨(s,n),?_,?_,h⟩
  · intro x
    by_cases hx : x ∈ K
    · simp [ind,hx,h₁ x hx]
    · rw [ind,indicator_of_notMem hx]
      exact (probe_mem _ _).1
  · intro x
    by_cases hx : x ∈ V
    · rw [ind,indicator_of_mem hx]
      exact (probe_mem _ _).2
    · rw [ind,indicator_of_notMem hx]
      exact le_of_eq (Function.notMem_support.mp (mt (@h x) hx))

lemma integral_ind {μ : Measure ℝ} {K : Set ℝ} (hK : MeasurableSet K) :
    (∫ x, ind K x ∂μ) = μ.real K := integral_indicator_one hK

lemma ind_mono {S T : Set ℝ} (h : S ⊆ T) : ind S ≤ ind T := by
  intro x
  by_cases hx : x ∈ S
  · simp [ind,hx,h hx]
  · by_cases hy : x ∈ T <;> simp [ind,hx,hy]

theorem probe_mass_limit {μ : Measure ℝ} [IsFiniteMeasure μ] {U K : Set ℝ} {c : ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hs : K ⊆ U) (he : μ (interior K) = μ K)
    (hc : 0 < c) {M : ℕ → (ℝ → ℝ) → ℝ} (hm : ∀ᶠ n in atTop, Monotone (M n) ∧ M n 0 = 0)
    (ht : ∀ i, Function.support (⇑(probe i)) ⊆ U →
      Tendsto (fun n => M n (probe i)) atTop (𝓝 (c * ∫ x, probe i x ∂μ))) :
    Tendsto (fun n => M n (ind K)) atTop (𝓝 (c * μ.real K)) := by
  rcases K.eq_empty_or_nonempty with h|hne
  · subst K
    simp only [measureReal_empty,mul_zero,ind,indicator_empty]
    exact tendsto_const_nhds.congr' (hm.mono fun _ h => h.2.symm)
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases ha' : a < 0
    · filter_upwards [hm] with n hn
      apply ha'.trans_le
      rw [← hn.2]
      apply hn.1
      intro x
      by_cases hx : x ∈ K <;> simp [ind,hx]
    have hp := div_nonneg (le_of_not_gt ha') hc.le
    have hr : ENNReal.ofReal (a/c) < μ (interior K) := by
      rw [he, ENNReal.ofReal_lt_iff_lt_toReal hp (measure_ne_top _ _),div_lt_iff₀ hc,mul_comm]
      exact ha
    obtain ⟨C,hC,hk,hlt⟩ :=
      isOpen_interior.measurableSet.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hr
    obtain ⟨i,hi,hi',hsub⟩ := probe_between hk
      (nonempty_of_measure_ne_zero (bot_le.trans_lt hlt).ne') isOpen_interior hC
    have hi₁ := integral_mono ((integrable_const (1:ℝ)).indicator hk.measurableSet)
      ((probe i).integrable μ) hi
    rw [show (∫ x, C.indicator (fun _ => (1:ℝ)) x ∂μ) = μ.real C from
      integral_ind hk.measurableSet] at hi₁
    have hlt' : a/c < ∫ x, probe i x ∂μ :=
      ((ENNReal.ofReal_lt_iff_lt_toReal hp (measure_ne_top _ _)).mp hlt).trans_le hi₁
    have hlim := ht i (hsub.trans (interior_subset.trans hs))
    filter_upwards [hm,hlim.eventually_const_lt ((div_lt_iff₀' hc).mp hlt')] with n hn hh
    exact hh.trans_le (hn.1 (hi'.trans (ind_mono interior_subset)))
  · intro b hb
    have hr : μ K < ENNReal.ofReal (b/c) := by
      rw [ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _),lt_div_iff₀' hc]
      exact hb
    obtain ⟨V,hv,hopen,hlt⟩ := K.exists_isOpen_lt_of_lt _ hr
    have hv' := hopen.inter hU
    obtain ⟨i,hi,hi',hsub⟩ := probe_between hK hne hv' (subset_inter hv hs)
    have hi₁ := integral_mono ((probe i).integrable μ)
      ((integrable_const (1:ℝ)).indicator hv'.measurableSet) hi'
    rw [show (∫ x, (V ∩ U).indicator (fun _ => (1:ℝ)) x ∂μ) = μ.real (V ∩ U) from
      integral_ind hv'.measurableSet] at hi₁
    have hlt' : (∫ x, probe i x ∂μ) < b/c :=
      hi₁.trans_lt ((measureReal_mono inter_subset_left).trans_lt
        ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hlt))
    have hlim := ht i (hsub.trans inter_subset_right)
    filter_upwards [hm,hlim.eventually_lt_const ((lt_div_iff₀' hc).mp hlt')] with n hn hh
    exact (hn.1 hi).trans_lt hh

end
end BLBC.Sweep
