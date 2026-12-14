import BLBC.Section4.Identity
import BLBC.Section4.Lower
import BLBC.Lemma22.Main

/-!
# The first sweep starting from unbounded admissible configurations
-/
namespace BLBC.Sweep
open Classical Finset MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

lemma lower_estimate {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    lower n u ≤ u^2/2 + 2 / n := by
  have hp : (0:ℝ) < n := by positivity
  let a : ℝ := (⌊u*n⌋₊ : ℝ) / n
  let b : ℝ := 1 / n
  have ha : a ≤ u := (div_le_iff₀ hp).mpr (Nat.floor_le (by positivity))
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hn)
  have hab : u < a + b := by
    unfold a b
    rw [← add_div,lt_div_iff₀ hp]
    exact Nat.lt_floor_add_one _
  have hr : roundUp n u = a + b := add_div _ _ _
  rw [lower,hr,show (2:ℝ)/n = 2*b by unfold b;ring]
  change (a+b)*(u-a/2) ≤ _
  nlinarith [sq_nonneg (u-a),mul_le_mul_of_nonneg_right hu' hb,
    mul_le_mul_of_nonneg_right hb' hb,mul_le_mul_of_nonneg_right hab.le hb]

theorem compact_inside {K : Set Pt} (hk : IsCompact K) (hs : K ⊆ Ω)
    {A : ℕ → Finset Pt} (hn : Tendsto (fun n => (A n).card) atTop atTop) :
    ∀ᶠ n in atTop, K ⊆ zonogon (A n) := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · exact Eventually.of_forall fun _ => Set.empty_subset _
  let d := fun x : Pt => min (x.2 - x.1^2/2) (x.1 - x.1^2/2 - x.2)
  have hd : Continuous d := by unfold d; fun_prop
  obtain ⟨y,hy,hmin⟩ := hk.exists_isMinOn hne hd.continuousOn
  obtain ⟨_,_,h₁,h₂⟩ := hs hy
  have hp : 0 < d y := lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂)
  have ht : Tendsto (fun n => (2:ℝ) / (A n).card) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [ht.eventually_lt_const hp,hn.eventually (eventually_gt_atTop 0)] with n hδ hn'
  intro x hx
  obtain ⟨hx₁,hx₂,_,_⟩ := hs hx
  have h := hδ.trans_le (hmin hx)
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h
  apply (vertical (v := x.2) hn' hx₁ hx₂).mpr
  constructor
  · linarith [lower_estimate hn' hx₁.le hx₂.le]
  · have hratio : 1 ≤ ((A n).card + 1:ℝ) / (A n).card := by
      rw [one_le_div (by positivity : 0 < ((A n).card:ℝ))]
      linarith
    unfold upper
    linarith [lower_estimate hn' (sub_nonneg.mpr hx₂.le) (sub_le_self _ hx₁.le)]

/-- Section 4 in one statement. All finite labels, graphs, measures and limits
are outputs. The only inputs are unbounded admissibility and the preceding
clique threshold. Lemma 2.2 supplies the nonprojective motions. -/
theorem first_sweep {L t Δ B : ℕ} (hB : ThmBound L t Δ B) (hb : 0 < B)
    (hu : UnboundedAdmissible L t Δ) :
    ∃ (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (w : ℕ → Pt → Pt)
      (μ η : FiniteMeasure PairMark) (τ : FiniteMeasure TripleMark),
      (∀ n, Admissible L t Δ (A n) (D n)) ∧
      (∀ n, IsMotion (A n) (w n) ∧ ¬ IsProjectiveOn (A n) (w n)) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      Tendsto (fun n => M (A n)) atTop (𝓝 μ) ∧
      Tendsto (fun n => H (A n)) atTop (𝓝 η) ∧
      Tendsto (fun n => T (A n)) atTop (𝓝 τ) ∧
      τ.map ends = η ∧ (η : Measure PairMark) ≤ μ ∧
      (μ : Measure PairMark) ≤ (B:ℝ≥0) • (η : Measure PairMark) ∧
      (∀ b, (τ.map (adj b) : Measure PairMark) ≤ (L:ℝ≥0) • (μ : Measure PairMark)) ∧
      (μ.map ranks : Measure Pt) = volume.restrict triangle ∧
      (∀ᵐ p ∂(τ : Measure TripleMark), 0 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧
        p.2.2.1 < p.2.2.2 ∧ p.2.2.2 < 1) ∧
      ((μ : Measure PairMark).withDensity gapDensity).map Prod.fst = volume.restrict Ω ∧
      (μ : Measure PairMark).map Prod.fst ≪ volume.restrict Ω ∧
      (η : Measure PairMark).map Prod.fst ≪ volume.restrict Ω ∧
      (τ : Measure TripleMark).map Prod.fst ≪ volume.restrict Ω := by
  have hnr := lemma_2_2 t L Δ hu
  unfold UnboundedNonrigid Rigid at hnr
  push Not at hnr
  choose A D ha hw hc using hnr
  choose w hw using hw
  obtain ⟨φ,μ,τ,hφ,hμ,hη,hτ⟩ := extract A
  have hn : Tendsto (fun n => (A (φ n)).card) atTop atTop :=
    tendsto_atTop_mono (fun n => hc (φ n)) hφ.tendsto_atTop
  have hl : ∀ n, LineBound (A (φ n)) L := fun n => (ha (φ n)).1
  obtain ⟨hle,hadj⟩ := limit_projections hl hμ hτ
  have hr := rank_marginal hn hμ
  have harea := area_identity hl hn hμ
  exact ⟨A ∘ φ,D ∘ φ,w ∘ φ,μ,τ.map ends,τ,fun n => ha (φ n),fun n => hw (φ n),
    hn,hμ,hη,hτ,rfl,hle,lemma_4_1 hB hb (D := D ∘ φ) (fun n => ha (φ n)) hn hμ hη,
    hadj,hr,strict_ae hr hadj,harea,spatial_ac hr harea rfl hle⟩

end
end BLBC.Sweep
