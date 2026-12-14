import Paper.Products
import BLBC.Section5.Lemma51

/-! Lemma 6.1, first assertion. Integrate each linear gradient component
on the tiles and use distributional convergence, independently of the
weak Jacobian theorem. The alternating numerator is the wedge with x
or with 1, allowing the finite tile integration estimate to be reused. -/
namespace BLBC.Sweep.Paper
open BoundedContinuousFunction
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 3000
variable {L : ℕ} {ι : Type}


def xmap := ContinuousLinearMap.fst ℝ ℝ ℝ
def ymap := ContinuousLinearMap.snd ℝ ℝ ℝ

lemma xcomp (F : Pt → ℝ) (x : Pt) :
    det2 (partials F x) (partials ymap x) = Jacobian.Paper.coord true F x := by
  simp only [det2,partials,ymap.hasFDerivAt.fderiv]
  simp [ymap,Jacobian.Paper.coord,partials]

lemma ycomp (F : Pt → ℝ) (x : Pt) :
    det2 (partials xmap x) (partials F x) = Jacobian.Paper.coord false F x := by
  simp only [det2,partials,xmap.hasFDerivAt.fderiv]
  simp [xmap,Jacobian.Paper.coord,partials]

theorem x_limit {A : ℕ → Finset Pt} {μ : FiniteMeasure PairMark}
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hL : ∀ n, LineBound (A n) L)
    (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 μ))
    {U : ℕ → C(Pt,ℝ)} {F : C(Pt,ℝ)} {C : ℝ≥0}
    (hU : ∀ n, U n ∈ anchored C)
    (hF : F ∈ anchored C)
    (ht : Tendsto U atTop (𝓝 F))
    (f : ℝ →ᵇ ℝ)
    (he : ∀ n, 2 ≤ (A n).card → Set.EqOn (potential (A n) f) (U n) (zonogon (A n)))
    (φ : Pt →ᵇ ℝ) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (hs : HasCompactSupport (⇑φ)) (hΩ : tsupport (⇑φ) ⊆ Ω) :
    (∫ x, φ x * det2 (partials F x) (partials ymap x)) =
      ∫ z : PairMark, φ z.1 * wedge f (coord true) z.2.1 z.2.2 ∂μ := by
  have ha : Tendsto (fun n => Jacobian.pairing φ (U n) ymap) atTop
      (𝓝 (Jacobian.pairing φ F ymap)) := by
    simp only [Jacobian.pairing,xcomp]
    exact Jacobian.Paper.distributional true (fun n => (hU n).1) hF.1
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht) hφ hs
  have he' (n : ℕ) (hp : 2 ≤ (A n).card) :
      Set.EqOn (potential (A n) (coord true)) ymap (zonogon (A n)) :=
    fun _ hx => potential_coord hp hx true
  have hb := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (wedgeTest φ f (coord true))
  refine tendsto_nhds_unique (ha.congr_dist ?_) hb
  have hδ : Tendsto (fun n => L / ((A n).card:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have herr := (hδ.const_mul (K:ℝ)).mul_const (2*‖f‖*‖coord true‖)
  rw [mul_zero,zero_mul] at herr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ herr
  filter_upwards [hn.eventually (eventually_ge_atTop 2),compact_inside hs hΩ hn] with n hp hi
  exact wedge_error hp (hL n) φ hi hφ f (coord true) (he n hp) (he' n hp)

theorem y_limit {A : ℕ → Finset Pt} {μ : FiniteMeasure PairMark}
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hL : ∀ n, LineBound (A n) L)
    (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 μ))
    {U : ℕ → C(Pt,ℝ)} {F : C(Pt,ℝ)} {C : ℝ≥0}
    (hU : ∀ n, U n ∈ anchored C)
    (hF : F ∈ anchored C)
    (ht : Tendsto U atTop (𝓝 F))
    (f : ℝ →ᵇ ℝ)
    (he : ∀ n, 2 ≤ (A n).card → Set.EqOn (potential (A n) f) (U n) (zonogon (A n)))
    (φ : Pt →ᵇ ℝ) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (hs : HasCompactSupport (⇑φ)) (hΩ : tsupport (⇑φ) ⊆ Ω) :
    (∫ x, φ x * det2 (partials xmap x) (partials F x)) =
      ∫ z : PairMark, φ z.1 * wedge (coord false) f z.2.1 z.2.2 ∂μ := by
  have ha : Tendsto (fun n => Jacobian.pairing φ xmap (U n)) atTop
      (𝓝 (Jacobian.pairing φ xmap F)) := by
    simp only [Jacobian.pairing,ycomp]
    exact Jacobian.Paper.distributional false (fun n => (hU n).1) hF.1
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht) hφ hs
  have he' (n : ℕ) (hp : 2 ≤ (A n).card) :
      Set.EqOn (potential (A n) (coord false)) xmap (zonogon (A n)) :=
    fun _ hx => potential_coord hp hx false
  have hb := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (wedgeTest φ (coord false) f)
  refine tendsto_nhds_unique (ha.congr_dist ?_) hb
  have hδ : Tendsto (fun n => L / ((A n).card:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have herr := (hδ.const_mul (K:ℝ)).mul_const (2*‖coord false‖*‖f‖)
  rw [mul_zero,zero_mul] at herr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ herr
  filter_upwards [hn.eventually (eventually_ge_atTop 2),compact_inside hs hΩ hn] with n hp hi
  exact wedge_error hp (hL n) φ hi hφ (coord false) f (he' n hp) (he n hp)


end
end BLBC.Sweep.Paper
