import Paper.Positive
/-! Take the positive part and expectation at finite size. Pass to the
local process at a fixed radius with the first Fatou inequality. -/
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
variable {f g : C(Ends,ℝ)}


theorem positive_part (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ x ∈ P, x ∈ square)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P Del)
    (hf : sandwich p r f g) (hn : 0 < P.card) (hr : 0 < R) (v : Pt → Pt) :
    value (law m P Del v : Measure Process) (fun ω => max (deficitAt (probe f g B) hr ω) 0) ≤
      ENNReal.ofReal (Manuscript.factor Q 0 B Δ * (1/(P.card:ℝ) + 2 * Real.sqrt 2 / R)) := by
  rw [law_map,value,lintegral_map ((deficit_measurable _ hr).max measurable_const).ennreal_ofReal
    (raw_meas _ _ _)]
  have hi := (err_int m P p r B R).div_const ((R:ℝ)^2)
  have hh : ∀ᵐ q ∂(m : Measure Pt), 0 ≤ err P p r B R q / (R:ℝ)^2 :=
    .of_forall fun _ => div_nonneg (sum_nonneg fun _ _ => le_max_right _ _) (sq_nonneg _)
  apply le_trans _ (ENNReal.ofReal_le_ofReal (err_bound hm hv hs hB hb ha hn hr p r))
  rw [ofReal_integral_eq_lintegral_ofReal hi hh]
  exact lintegral_mono fun q => ENNReal.ofReal_le_ofReal (sample_bound hx hs hf hr B Del v q)

theorem fixed_radius (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (hs : ∀ n, ∀ x ∈ A n, x ∈ square)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hl : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π))
    (hf : sandwich p r f g) (hr : 0 < R) :
    value (π : Measure Process) (fun ω => max (deficitAt (probe f g B) hr ω) 0) ≤
      ENNReal.ofReal (Manuscript.factor Q 0 B Δ * (2 * Real.sqrt 2 / R)) := by
  have ha' : Tendsto (fun n => 1/((A n).card:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have h := ENNReal.tendsto_ofReal ((ha'.add_const (2 * Real.sqrt 2 / R)).const_mul
    (Manuscript.factor Q 0 B Δ))
  rw [zero_add] at h
  refine first_fatou hl ((deficit_measurable _ _).max measurable_const)
    (fun _ => le_max_right _ _) ((finite_ae hm hv hn hl).mono fun _ hω =>
      (deficit_continuous _ _ hω).max continuousAt_const) h ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n h
  exact Paper.positive_part hm hv (hx n) (hs n) hB hb (ha n) hf h hr (v n)

end
end BLBC.Sweep.Local.Paper
