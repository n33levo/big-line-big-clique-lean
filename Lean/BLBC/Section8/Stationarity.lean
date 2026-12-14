import BLBC.Section8.Shift

/-!
# Stationarity for both integer generators

The limit keeps the sampled center fixed under translations.
The finite comparison changes the recorded center by g/n.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

lemma small_move (hn : Tendsto (fun n => (A n).card) atTop atTop) (g : Grid) :
    Tendsto (fun n => ((A n).card:ℝ)⁻¹ • vector g) atTop (𝓝 (0:Pt)) := by
  have h : Tendsto (fun n => ((A n).card:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop
  simpa only [zero_smul] using h.smul (tendsto_const_nhds (x := vector g))

lemma move_limit (hn : Tendsto (fun n => (A n).card) atTop atTop) (g : Grid) (ω : Process) :
    Tendsto (fun z : ℕ × Process => move (A z.1).card g z.2) (atTop ×ˢ 𝓝 ω) (𝓝 (shift g ω)) := by
  have hu := (small_move hn g).comp (tendsto_fst (f := atTop) (g := 𝓝 ω))
  have hv : Tendsto (fun z : ℕ × Process => z.2) (atTop ×ˢ 𝓝 ω) (𝓝 ω) := tendsto_snd
  have hh := hv.fst_nhds.add hu
  rw [add_zero] at hh
  exact hh.prodMk_nhds (((shift_cont g).tendsto ω).comp hv).snd_nhds

lemma law_move (m : ProbabilityMeasure Pt) {P : Finset Pt} (hn : 0 < P.card)
    (D : SimpleGraph Pt) (w : Pt → Pt) (g : Grid) :
    (law m P D w).map (move P.card g) = m.map
      (raw P D w ∘ translated ((P.card:ℝ)⁻¹ • vector g)) := by
  apply Subtype.ext
  change (law m P D w : Measure Process).map (move P.card g) =
    (m : Measure Pt).map _
  rw [law_map,Measure.map_map (move_cont _ _).measurable (raw_meas _ _ _),raw_translate hn]

theorem stationary (hm : (m : Measure Pt) = centers Q) (hc : IsCompact Q) (hv : 0 < volume Q)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (ht : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π)) (g : Grid) :
    MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process) := by
  let _ := TopologicalSpace.metrizableSpaceMetric Process
  have h₁ := Second.varying_map ht (fun n => (move_cont (A n).card g).measurable)
    (shift_cont g).measurable (.of_forall (move_limit hn g))
  have h₂ := translated_limit hm hc hv (small_move hn g)
    (fun n => raw_meas (A n) (D n) (v n)) ht
  have he : π.map (shift g) = π := by
    refine tendsto_nhds_unique (h₁.congr' ?_) h₂
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n h
    exact law_move m h (D n) (v n) g
  exact ⟨(shift_cont g).measurable,congrArg (fun μ : ProbabilityMeasure Process =>
    (μ : Measure Process)) he⟩

end
end BLBC.Sweep.Local
