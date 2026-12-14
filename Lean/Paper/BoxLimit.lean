import Paper.UnitMass

/-! The exact indicator statistic is a.s. continuous at each fixed radius. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset BLBC.Sweep.Local.Manuscript
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1500000
variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}
  {P J : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {r : ℕ × ℕ}
open BLBC.Sweep.Manuscript.First
open BLBC.Sweep.Paper
open BLBC.Sweep.Paper renaming rect → rankBox
variable {S : Set Pt} {ω : Process} {φ : ℕ → ℕ}

lemma avoids_slot (hw : validLists ω) (he : clearAt π ω S)
    {g : Grid} {k : ℕ} (hk : k < size ω g) :
    pairAbscissas (atSlot ω g k).2 ∉ frontier S := by
  have h := he.2 1
  simp only [scaled,Nat.cast_one,one_pow,inv_one,one_smul] at h
  have ha := ae_of_ae_map (shrink_cont 1).measurable.aemeasurable h
  have h' := Measure.ae_sum_iff.mp (Measure.ae_sum_iff.mp ha g) k
  rw [contribution,ite_eq_left ((hw g k).mpr hk),ae_dirac_eq] at h'
  exact h'

lemma weight_cont (hb : 0 < B) (R : ℕ) {z : Marked}
    (he : pairAbscissas z.2 ∉ frontier S) : ContinuousAt (markedWeight S B R) z := by
  rw [show markedWeight S B R = _ from funext (weight_eq hb S R)]
  have ht : Continuous ψ := tent_cont.div_const _
  have hi : ContinuousAt (S.indicator (fun _ => (1:ℝ))) (pairAbscissas z.2) :=
    continuous_const.continuousOn.continuousAt_indicator he
  have hd : Continuous (fun z : Bool => if z = true then (1:ℝ) else 0) :=
    continuous_of_discreteTopology
  exact ((ht.comp (shrink_cont R).fst).continuousAt.mul
    (hi.comp (f := fun u : Marked => pairAbscissas u.2) (pairAbscissas_cont.comp continuous_snd).continuousAt)).mul
      (continuousAt_const.sub (hd.comp (flags_cont.comp continuous_snd)).continuousAt)

lemma statistic_cont (hb : 0 < B) (R : ℕ)
    (hw : validLists ω) (he : clearAt π ω S) : ContinuousAt (statistic S B R) ω := by
  have hf : finiteLists ω := fun g => ⟨size ω g, fun h => (lt_irrefl _) ((hw _ _).mp h)⟩
  unfold statistic
  refine ContinuousAt.div_const ?_ _
  refine tendsto_finsetSum _ fun g _ => ?_
  have hs := (stops_open g _).eventually_mem ((stops_iff ω g _).mpr ⟨hf _,rfl⟩)
  have ht : ContinuousAt (fun w => ∑ k ∈ Finset.range (size ω g),
      markedWeight S B R (atSlot w g k)) ω :=
    tendsto_finsetSum _ fun k hk =>
      (weight_cont hb R (avoids_slot hw he (mem_range.mp hk))).comp (f := fun w => atSlot w g k) (atSlot_cont g k).continuousAt
  apply ht.congr
  filter_upwards [hs] with y hy
  rw [((stops_iff _ _ _).mp hy).2]

lemma expanded_deficit (hw : validLists ω) (g : C(Details,ℝ)) (hr : 0 < R) :
    deficitAt g hr ω = (∑ a ∈ box (R*2), ∑ k ∈ Finset.range (size ω a),
      tent (shrink R (atSlot ω a k)).1 * g (atSlot ω a k).2) / (R:ℝ)^2 := by
  rw [deficitAt,evaluate_eq _ hw,integral_box hw (spatialTest g hr).cont
    (spatialTest g hr).compact (R := (R:ℝ)*2)]
  · rfl
  intro z h
  have he : 2 ≤ ‖(shrink R z).1‖ := by
    rw [shrink]
    simp only [norm_smul,norm_inv,Real.norm_natCast,le_inv_mul_iff₀ (by positivity : (0:ℝ) < R)]
    exact h.le
  simp only [spatialTest,Function.comp_apply,Manuscript.joint,tent_zero he,zero_mul]

lemma statistic_eq (hw : validLists ω) (he : clearAt π ω S) (B : ℕ) (hr : 0 < R) :
    statistic S B R ω = (mass * B)⁻¹ * Z S B hr ω := by
  have h := (to_Z hw he B hr).const_mul (mass * B)⁻¹
  refine tendsto_nhds_unique ?_ h
  simp_rw [expanded_deficit hw, ← mul_div_assoc, Finset.mul_sum]
  unfold statistic
  refine Tendsto.div_const (tendsto_finsetSum _ fun a _ =>
    tendsto_finsetSum _ fun k hk => ?_) _
  have hx := avoids_slot hw he (mem_range.mp hk)
  have hp := probe_limit (z := (atSlot ω a k).2) (lower_limit hx) (upper_limit hx) B
  have hq := (hp.const_mul (tent (shrink R (atSlot ω a k)).1)).const_mul (mass * B)⁻¹
  rw [markedWeight,ψ,show ∀ t w : ℝ, t / mass * ((B:ℝ)⁻¹ * w) =
    (mass * B)⁻¹ * (t * w) by intros; rw [mul_inv]; ring]
  exact hq

end
end BLBC.Sweep.Local.Paper
