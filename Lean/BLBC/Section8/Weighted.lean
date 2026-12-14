import BLBC.Section8.ZoomError

/-!
# Comparing tested Jacobians with weighted spatial averages
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


def stat (R : ℕ) (a : ℝ) (f : C(Details,ℝ)) (ω : Process) :=
  ∫ z, weight a f z ∂scaled ω R

def jac (i j : Test) (R : ℕ) (ω : Process) :=
  Jacobian.pairing (cone 1) (blow i ω R) (blow j ω R)

variable {R L : ℕ} {P : Finset Pt} {q : Pt} {ω : Process} {φ : ℕ → ℕ}
  {ν : Measure Details} [IsFiniteMeasure ν]

lemma comp_shrink_compact (hR : 0 < R) (a : ℝ) (f : C(Details,ℝ)) :
    HasCompactSupport (weight a f ∘ shrink R) := by
  apply (spatial_compact (R*a)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (spatial_compact _).isClosed
  intro z hz
  change ‖z.1‖ ≤ R*a
  apply le_of_not_gt
  intro h
  have he : a ≤ ‖(shrink R z).1‖ := by
    rw [shrink]
    simp only [norm_smul,norm_inv,Real.norm_natCast,le_inv_mul_iff₀ (by positivity : (0:ℝ) < R)]
    exact h.le
  exact hz (by rw [Function.comp_apply,weight,cone_zero he,zero_mul])

lemma stat_eq (ω : Process) (R : ℕ) (a : ℝ) (f : C(Details,ℝ)) :
    stat R a f ω = (∫ z, (weight a f ∘ shrink R) z ∂counting ω) / (R:ℝ)^2 := by
  rw [stat,scaled,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_pow,
    ENNReal.toReal_natCast,integral_map (shrink_cont _).measurable.aemeasurable
      (weight_cont _ _).aestronglyMeasurable,smul_eq_mul,div_eq_inv_mul]
  rfl

lemma stat_raw (hs : ∀ x ∈ P, x ∈ square) (hR : 0 < R)
    (D : SimpleGraph Pt) (v : Pt → Pt) (q : Pt) (a : ℝ) (f : C(Details,ℝ)) :
    stat R a f (raw P D v q) =
      ∑ p ∈ pairs P, cone a (tagAt P R q p) * f (physical P D v q p).2 / (R:ℝ)^2 := by
  rw [stat_eq,physical_sum hs D v q ((weight_cont _ _).comp (shrink_cont _))
    (comp_shrink_compact hR _ _),Finset.sum_div]
  rfl

theorem jac_error (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ x ∈ P, x ∈ square)
    (hl : LineBound P L) (hn : 2 ≤ P.card) (hR : 0 < R) (hL : L ≤ R)
    (hu : ∀ x, ‖x‖ ≤ 1 → back P.card R q x ∈ Second.polygon P)
    (D : SimpleGraph Pt) (v : Pt → Pt) (i j : Test) :
    dist (jac i j R (raw P D v q)) (stat R 1 (wedgeMark i j) (raw P D v q)) ≤
      (L / (R:ℝ) * factor i j) * stat R 3 1 (raw P D v q) := by
  rw [jac,zoom_sum hx hs hn hR (cone_lip 1).continuous
    (fun x h => hu x (le_of_not_gt fun he => h (cone_zero he.le))),
    stat_raw hs hR,stat_raw hs hR,Real.dist_eq,← sum_sub_distrib,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  obtain ⟨hi,hj,_⟩ := mem_pairs.mp hp
  simp only [wedgeMark,ContinuousMap.coe_mk,pairAbscissas,xy,ends,physical,pack,unitCoord,
    clip_eq (hs _ hi).1,clip_eq (hs _ hj).1,ContinuousMap.one_apply,mul_one]
  exact per_tile hx hs hl hR hL hp q i j

theorem stat_limit (ha : OnPlane ω φ ν) (a : ℝ) (f : C(Details,ℝ)) :
    Tendsto (fun k => stat (φ k).factorial a f ω) atTop
      (𝓝 ((∫ x, cone a x) * ∫ z, f z ∂ν)) := by
  rw [← integral_prod_mul]
  exact ha _ (weight_cont a f) (weight_compact a f)

lemma wedgeMark_integral (ν : Measure Details) (i j : Test) :
    (∫ z, wedgeMark i j z ∂ν) = bracket (pairCount ν) (test i) (test j) := by
  have hc : Continuous (fun p : Pt => wedge (test i) (test j) p.1 p.2) := by
    unfold wedge
    fun_prop
  rw [bracket,pairCount,integral_map pairAbscissas_cont.measurable.aemeasurable
    hc.aestronglyMeasurable]
  rfl

end
end BLBC.Sweep.Local

