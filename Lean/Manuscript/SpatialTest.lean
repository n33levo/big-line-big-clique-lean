import Manuscript.TestWeight
import Manuscript.Observers
import Manuscript.Bands
import BLBC.Section8.Weighted

/-! A continuous spatial test for both limits in Lemma 11.2. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

variable {P : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {ε : ℝ} {f : C(Ends,ℝ)}

lemma tent_zero {x : Pt} (h : 2 ≤ ‖x‖) : tent x = 0 := by
  have hc : dist centre 0 = 1 := by
    simp [centre]
  have ht := dist_triangle x centre 0
  rw [hc,dist_zero_right] at ht
  exact max_eq_right (by linarith)

lemma tent_mass : 0 < ∫ x, tent x := by
  have hs : HasCompactSupport tent := by
    apply (isCompact_closedBall (0:Pt) 2).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hx (tent_zero h.le)
  exact tent_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs tent_nn
    (x := centre) (by simp [tent])

def joint (g : C(Details,ℝ)) (z : Marked) := tent z.1 * g z.2

lemma joint_cont (g : C(Details,ℝ)) : Continuous (joint g) :=
  (tent_cont.comp continuous_fst).mul (g.continuous.comp continuous_snd)

lemma joint_compact (g : C(Details,ℝ)) : HasCompactSupport (joint g) := by
  apply (spatial_compact 2).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (spatial_compact _).isClosed
  intro z hz
  change ‖z.1‖ ≤ 2
  exact le_of_not_gt fun h => hz (by rw [joint,tent_zero h.le,zero_mul])

def spatialTest (g : C(Details,ℝ)) (hR : 0 < R) : ProbeTest :=
  ⟨joint g ∘ shrink R,(joint_cont g).comp (shrink_cont R),by
    apply (spatial_compact (R*2)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (spatial_compact _).isClosed
    intro z hz
    change ‖z.1‖ ≤ R*2
    apply le_of_not_gt
    intro h
    have he : 2 ≤ ‖(shrink R z).1‖ := by
      rw [shrink]
      simp only [norm_smul,norm_inv,Real.norm_natCast,le_inv_mul_iff₀ (by positivity : (0:ℝ) < R)]
      exact h.le
    exact hz (by rw [Function.comp_apply,joint,tent_zero he,zero_mul])⟩

def diff (f : C(Ends,ℝ)) (B : ℕ) (ε : ℝ) := allTest f - paid f B ε
def deficitAt (g : C(Details,ℝ)) (hR : 0 < R) (ω : Process) :=
  evaluate (spatialTest g hR) ω / (R:ℝ)^2

lemma deficit_measurable (g : C(Details,ℝ)) (hR : 0 < R) :
    Measurable (deficitAt g hR) := (evaluate_meas _).div_const _

lemma deficit_continuous (g : C(Details,ℝ)) (hR : 0 < R) {ω : Process} (hw : finiteLists ω) :
    ContinuousAt (deficitAt g hR) ω := (evaluate_cont _ hw).div_const _

lemma deficit_eq (g : C(Details,ℝ)) (hR : 0 < R) {ω : Process} (hw : validLists ω) :
    deficitAt g hR ω = ∫ z, joint g z ∂scaled ω R := by
  rw [deficitAt,evaluate_eq _ hw,scaled,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_pow,
    ENNReal.toReal_natCast,integral_map (shrink_cont _).measurable.aemeasurable
      (joint_cont _).aestronglyMeasurable,smul_eq_mul,div_eq_inv_mul]
  rfl

def total (P : Finset Pt) (R B : ℕ) (f : C(Ends,ℝ)) (ε : ℝ) (q : Pt) :=
  ∑ l ∈ pairs P, weight P.card R (Second.origin P l.1 l.2) q * coeff P f B ε l

lemma deficit_finite (hs : ∀ x ∈ P, x ∈ square) (hR : 0 < R)
    (D : SimpleGraph Pt) (v : Pt → Pt) (q : Pt) (B : ℕ) (f : C(Ends,ℝ)) (ε : ℝ) :
    deficitAt (diff f B ε) hR (raw P D v q) = total P R B f ε q / (R:ℝ)^2 := by
  rw [deficitAt,evaluate_eq _ (valid_raw _ _ _ _),physical_sum hs _ _ _
    (spatialTest _ hR).cont (spatialTest _ hR).compact]
  apply congrArg (· / (R:ℝ)^2)
  refine sum_congr rfl fun l hl => ?_
  simp only [spatialTest,Function.comp_apply,joint,shrink,diff,ContinuousMap.sub_apply,
    hidden_paid v q f B ε hl]
  rfl

theorem deficit_limit {φ : ℕ → ℕ} {ω : Process} {ν : Measure Details} [IsFiniteMeasure ν]
    (hw : validLists ω) (ha : OnPlane ω φ ν) (g : C(Details,ℝ)) :
    Tendsto (fun k => deficitAt g (Nat.factorial_pos (φ k)) ω) atTop
      (𝓝 ((∫ x, tent x) * ∫ z, g z ∂ν)) := by
  simp_rw [deficit_eq _ _ hw]
  rw [← integral_prod_mul]
  exact ha _ (joint_cont g) (joint_compact g)

end
end BLBC.Sweep.Local.Manuscript
