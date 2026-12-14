import BLBC.Section8.NoLoss

/-!
# Weak limit after adjoining a uniform offset and shifting the spatial mark
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Second

abbrev Sample := PairData × Pt

lemma cell_volume : volume unitCell = 1 := by
  simpa [window,vector_zero] using window_volume 0

lemma cell_meas : MeasurableSet unitCell := measurableSet_Ico.prod measurableSet_Ico

def uniform : ProbabilityMeasure Pt :=
  ⟨volume.restrict unitCell,⟨by rw [Measure.restrict_apply_univ,cell_volume]⟩⟩

def relocate (n : ℕ) (s : Sample) : Sample := ((unzoom n s.1.1 s.2,s.1.2),s.2)

def resample (n : ℕ) (μ : FiniteMeasure PairData) :=
  (μ.prod uniform.toFiniteMeasure).map (relocate n)

lemma relocate_cont (n : ℕ) : Continuous (relocate n) := by unfold relocate unzoom; fun_prop

variable {N : ℕ → ℕ} {μ : FiniteMeasure PairData} {ρ : ℕ → FiniteMeasure PairData}

lemma relocate_limit (hn : Tendsto N atTop atTop) (s : Sample) :
    Tendsto (fun t : ℕ × Sample => relocate (N t.1) t.2) (atTop ×ˢ 𝓝 s) (𝓝 s) := by
  have ht : Tendsto (fun t : ℕ × Sample => t.2) (atTop ×ˢ 𝓝 s) (𝓝 s) := tendsto_snd
  have h : Tendsto (fun t : ℕ × Sample => (N t.1:ℝ)⁻¹) (atTop ×ˢ 𝓝 s) (𝓝 0) :=
    ((tendsto_natCast_atTop_atTop.comp hn).comp tendsto_fst).inv_tendsto_atTop
  have he := ht.fst_nhds.fst_nhds.sub (h.smul ht.snd_nhds)
  rw [zero_smul,sub_zero] at he
  exact (he.prodMk_nhds ht.fst_nhds.snd_nhds).prodMk_nhds ht.snd_nhds

lemma scaled_prod (μ : FiniteMeasure PairData) :
    μ.prod uniform.toFiniteMeasure = μ.mass • (μ.normalize.prod uniform).toFiniteMeasure := by
  apply Subtype.ext
  change (μ : Measure PairData).prod (uniform : Measure Pt) =
    μ.mass • (μ.normalize : Measure PairData).prod (uniform : Measure Pt)
  have he : (μ : Measure PairData) = μ.mass • (μ.normalize : Measure PairData) :=
    congrArg (fun ν : FiniteMeasure PairData => (ν : Measure PairData)) μ.self_eq_mass_smul_normalize
  rw [he,Measure.prod_smul_left]

lemma scaled_resample (n : ℕ) (μ : FiniteMeasure PairData) :
    resample n μ = μ.mass • ((μ.normalize.prod uniform).map (relocate n)).toFiniteMeasure := by
  rw [resample,scaled_prod,FiniteMeasure.map_smul _ (relocate_cont _).measurable.aemeasurable]
  rfl

theorem resample_limit (hn : Tendsto N atTop atTop) (ht : Tendsto ρ atTop (𝓝 μ)) :
    Tendsto (fun n => resample (N n) (ρ n)) atTop (𝓝 (μ.prod uniform.toFiniteMeasure)) := by
  by_cases hu : μ = 0
  · subst μ
    rw [FiniteMeasure.zero_prod]
    apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
    have hm := ht.mass.mul (tendsto_const_nhds (x := uniform.toFiniteMeasure.mass))
    rw [show (0 : FiniteMeasure PairData).mass = 0 from rfl,zero_mul] at hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun _ => bot_le) (fun n => ?_)
    rw [← FiniteMeasure.mass_prod]
    exact FiniteMeasure.mass_map_le (relocate_cont _).measurable.aemeasurable
  have hh := FiniteMeasure.tendsto_normalize_of_tendsto ht hu
  have hp : Tendsto (fun n => (ρ n).normalize.prod uniform) atTop
      (𝓝 (μ.normalize.prod uniform)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (hh.prodMk_nhds tendsto_const_nhds)
  have hm := varying_map hp (fun n => (relocate_cont (N n)).measurable)
    measurable_id (ae_of_all _ (relocate_limit hn))
  have hid : (μ.normalize.prod uniform).map id = μ.normalize.prod uniform := by
    apply Subtype.ext
    exact Measure.map_id
  rw [hid] at hm
  have hf : Tendsto (fun n => (((ρ n).normalize.prod uniform).map (relocate (N n))).toFiniteMeasure)
      atTop (𝓝 (μ.normalize.prod uniform).toFiniteMeasure) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm)
  rw [scaled_prod]
  exact (ht.mass.smul hf).congr' (Eventually.of_forall fun n => (scaled_resample _ _).symm)

end
end BLBC.Sweep.Local

