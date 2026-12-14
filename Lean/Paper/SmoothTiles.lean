import Paper.SmoothTest

/-! Integration over each enlarged tile with the smooth test on p. 23.
The comparison includes the factor R⁻² from the area. -/
namespace BLBC.Sweep.Local.Paper.Smooth
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 900000

def stat (R : ℕ) (f : C(Details,ℝ)) (ω : Process) :=
  ∫ z, weight f z ∂scaled ω R

def jac (i j : Test) (R : ℕ) (ω : Process) :=
  Jacobian.pairing (bump) (blow i ω R) (blow j ω R)

variable {R L : ℕ} {P : Finset Pt} {q : Pt} {ω : Process} {φ : ℕ → ℕ}
  {ν : Measure Details} [IsFiniteMeasure ν]

lemma comp_shrink_compact (hR : 0 < R) (f : C(Details,ℝ)) :
    HasCompactSupport (weight f ∘ shrink R) := by
  apply (spatial_compact (R)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (spatial_compact _).isClosed
  intro z hz
  change ‖z.1‖ ≤ R
  apply le_of_not_gt
  intro h
  have he : (1:ℝ) ≤ ‖(shrink R z).1‖ := by
    rw [shrink]
    simp only [norm_smul,norm_inv,Real.norm_natCast,le_inv_mul_iff₀ (by positivity : (0:ℝ) < R)]
    simpa using h.le
  exact hz (by rw [Function.comp_apply,weight,vanishes he,zero_mul])

lemma stat_eq (ω : Process) (R : ℕ) (f : C(Details,ℝ)) :
    stat R f ω = (∫ z, (weight f ∘ shrink R) z ∂counting ω) / (R:ℝ)^2 := by
  rw [stat,scaled,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_pow,
    ENNReal.toReal_natCast,integral_map (shrink_cont _).measurable.aemeasurable
      (weight_cont _).aestronglyMeasurable,smul_eq_mul,div_eq_inv_mul]
  rfl

lemma stat_raw (hs : ∀ x ∈ P, x ∈ square) (hR : 0 < R)
    (D : SimpleGraph Pt) (v : Pt → Pt) (q : Pt) (f : C(Details,ℝ)) :
    stat R f (raw P D v q) =
      ∑ p ∈ pairs P, bump (tagAt P R q p) * f (physical P D v q p).2 / (R:ℝ)^2 := by
  rw [stat_eq,physical_sum hs D v q ((weight_cont _).comp (shrink_cont _))
    (comp_shrink_compact hR _),Finset.sum_div]
  rfl

theorem jac_error (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ x ∈ P, x ∈ square)
    (hl : LineBound P L) (hn : 2 ≤ P.card) (hR : 0 < R) (hL : L ≤ R)
    (hu : ∀ x, ‖x‖ ≤ 1 → back P.card R q x ∈ Second.polygon P)
    (D : SimpleGraph Pt) (v : Pt → Pt) (i j : Test) :
    dist (jac i j R (raw P D v q)) (stat R (wedgeMark i j) (raw P D v q)) ≤
      (K * (L / (R:ℝ)) * factor i j) * Local.stat R 3 1 (raw P D v q) := by
  rw [jac,zoom_sum hx hs hn hR lip.continuous
    (fun x h => hu x (le_of_not_gt fun he => h (vanishes he.le))),
    stat_raw hs hR,Local.stat_raw hs hR,Real.dist_eq,← sum_sub_distrib,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  obtain ⟨hi,hj,_⟩ := mem_pairs.mp hp
  simp only [wedgeMark,ContinuousMap.coe_mk,pairAbscissas,xy,ends,physical,pack,unitCoord,
    clip_eq (hs _ hi).1,clip_eq (hs _ hj).1,ContinuousMap.one_apply,mul_one]
  exact per_tile hx hs hl hR hL hp q i j

theorem stat_limit (ha : OnPlane ω φ ν) (f : C(Details,ℝ)) :
    Tendsto (fun k => stat (φ k).factorial f ω) atTop
      (𝓝 ((∫ x, bump x) * ∫ z, f z ∂ν)) := by
  rw [← integral_prod_mul]
  exact ha _ (weight_cont f) (weight_compact f)

end
end BLBC.Sweep.Local.Paper.Smooth
