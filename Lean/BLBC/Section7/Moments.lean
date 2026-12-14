import BLBC.Section7.Path

/-!
# The empirical moment matrix

Affine cut heights can be used directly as the fractional
coefficients of the zonogon. This gives exact inclusion of the
empirical moment image at each order.
-/
namespace BLBC.Sweep.Second
open MeasureTheory Filter Topology Set Finset BoundedContinuousFunction
noncomputable section

def marginal (P : Finset Pt) : Measure ℝ := empirical P Prod.fst
def moments (ξ : Measure ℝ) : Pt := (meanX ξ,momentXX ξ)

variable {P : Finset Pt} {A : ℕ → Finset Pt} {ξ : Measure ℝ} [IsProbabilityMeasure ξ]
  {ν : ProbabilityMeasure Pt}

lemma finite_linear (hn : 0 < P.card) (p : Pt) :
    point P (fun i => line p i.1) = linear (marginal P) p := by
  have h₁ : meanX (marginal P) = (∑ i ∈ P, i.1) / P.card :=
    empirical_integral hn Prod.fst id
  have h₂ : momentXX (marginal P) = (∑ i ∈ P, i.1 ^ 2) / P.card :=
    empirical_integral hn Prod.fst (fun x => x^2)
  have hc : (P.card:ℝ) ≠ 0 := by positivity
  rw [linear,h₁,h₂]
  ext
  · simp only [point,line,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    field_simp
  · simp only [point,line,add_mul,mul_assoc,← sq,sum_add_distrib,← mul_sum]
    ring

lemma linear_in_polygon (hn : 0 < P.card) (hs : ∀ i ∈ P, i ∈ square) {p : Pt} (hp : p ∈ domain) :
    linear (marginal P) p ∈ polygon P :=
  ⟨_,(fun i hi => Ioo_subset_Icc_self (hp i.1 (hs i hi).1)),finite_linear hn p⟩

lemma marginal_limit (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (ha : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν)) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ u, f u ∂marginal (A n)) atTop (𝓝 (∫ u, f u ∂ξ)) := by
  let g := f.compContinuous (⟨Prod.fst,continuous_fst⟩ : C(Pt,ℝ))
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ha g
  have hlim : (∫ z, g z ∂(ν : Measure Pt)) = ∫ u, f u ∂ξ := by
    rw [he]
    change (∫ z, f z.1 ∂ξ.prod unitVolume) = _
    rw [integral_fun_fst f,probReal_univ,one_smul]
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n hne
  exact (empirical_integral hne id g).trans (empirical_integral hne Prod.fst f).symm

lemma marginal_unit (hn : 0 < P.card) (hs : ∀ i ∈ P, i ∈ square) :
    ∀ᵐ x ∂marginal P, x ∈ Icc (0:ℝ) 1 := by
  rw [ae_iff]
  change (empirical P Prod.fst : Measure ℝ) (Icc (0:ℝ) 1)ᶜ = 0
  by_contra! h
  obtain ⟨i,hi,hm⟩ := empirical_mem (card_pos.mp hn) measurableSet_Icc.compl (pos_of_ne_zero h)
  exact hm (hs _ hi).1

lemma moments_eq {η : Measure ℝ} (hm : ∀ᵐ u ∂η, u ∈ Icc (0:ℝ) 1) :
    moments η = (∫ u, clip u ∂η,∫ u, (clip * clip) u ∂η) := by
  exact Prod.ext (integral_congr_ae (hm.mono fun _ h => (clip_eq h).symm))
    (integral_congr_ae (hm.mono fun u h => by simp [clip_eq h,sq]))

lemma moments_limit (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (ha : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν))
    (hs : ∀ n, ∀ i ∈ A n, i ∈ square) :
    Tendsto (fun n => moments (marginal (A n))) atTop (𝓝 (moments ξ)) := by
  rw [moments_eq hξ]
  refine ((marginal_limit he hn ha clip).prodMk_nhds (marginal_limit he hn ha
    (clip * clip))).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n hne
  exact (moments_eq (marginal_unit hne (hs n))).symm

end
end BLBC.Sweep.Second
