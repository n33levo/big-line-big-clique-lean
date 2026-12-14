import BLBC.Section8.Slices

/-!
# Integrating tests that are constant in space on each mesh cell
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


lemma spatial_compact (R : ℝ) : IsCompact (spatial R) := by
  have h : spatial R = closedBall (0:Pt) R ×ˢ (Set.univ : Set Details) := by
    ext z
    simp [spatial]
  rw [h]
  exact (isCompact_closedBall _ _).prod isCompact_univ

lemma scaled_local {ω : Process} (hw : validLists ω) {n : ℕ} (hn : 0 < n) :
    IsLocallyFiniteMeasure (scaled ω n) := by
  have := counting_locally_finite hw
  constructor
  intro z
  let R := ‖z.1‖+1
  refine ⟨spatial R,(continuous_fst.norm.continuousAt).eventually
    (ge_mem_nhds (lt_add_one ‖z.1‖)),?_⟩
  rw [scaled,smul_apply,smul_eq_mul,Measure.map_apply (shrink_cont n).measurable
    (spatial_compact R).measurableSet]
  refine ENNReal.mul_lt_top (by finiteness) (lt_of_le_of_lt (measure_mono ?_)
    ((spatial_compact ((n:ℝ)*R)).measure_lt_top (μ := counting ω)))
  intro x hx
  change ‖(n:ℝ)⁻¹ • x.1‖ ≤ R at hx
  rw [norm_smul,norm_inv,Real.norm_natCast,inv_mul_le_iff₀ (by positivity)] at hx
  exact hx

lemma mesh_dist (d : ℕ) (x : Pt) : dist x (node d (cellIndex d x)) ≤ 1 := by
  apply (near_node _ _).trans
  exact inv_le_one_of_one_le₀ (by exact_mod_cast denom_pos d)

lemma patch_bound (d : ℕ) (g : Grid) : patch d g ⊆ spatial (1+‖node d g‖) := by
  intro z hz
  rw [← patch_iff.mp hz]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left
    (by rw [← dist_eq_norm]; exact mesh_dist _ _) _)

def term (d : ℕ) (g : Grid) (f : C(Details,ℝ)) :=
  (patch d g).indicator (fun z : Marked => f z.2)

def stairs (d : ℕ) (S : Finset Grid) (f : Grid → C(Details,ℝ)) :=
  fun z : Marked => ∑ g ∈ S, term d g (f g) z

variable {μ : Measure Marked} [IsLocallyFiniteMeasure μ]

lemma term_int (d : ℕ) (g : Grid) (f : C(Details,ℝ)) : Integrable (term d g f) μ := by
  apply (integrable_indicator_iff (patch_meas _ _)).mpr
  have hf : μ (patch d g) < ∞ :=
    lt_of_le_of_lt (measure_mono (patch_bound d g)) ((spatial_compact _).measure_lt_top (μ := μ))
  let _ : IsFiniteMeasure (μ.restrict (patch d g)) := ⟨by simpa using hf⟩
  exact (integrable_const ‖f‖).mono' (f.continuous.comp continuous_snd).aestronglyMeasurable
    (ae_of_all _ fun z => f.norm_coe_le_norm z.2)

lemma stairs_int (d : ℕ) (S : Finset Grid) (f : Grid → C(Details,ℝ)) :
    Integrable (stairs d S f) μ :=
  integrable_finsetSum _ (fun g _ => term_int d g (f g))

lemma stairs_integral (d : ℕ) (S : Finset Grid) (f : Grid → C(Details,ℝ)) :
    (∫ z, stairs d S f z ∂μ) = ∑ g ∈ S, ∫ x, f g x ∂slice d g μ := by
  unfold stairs
  rw [integral_finsetSum _ (fun g _ => term_int d g (f g))]
  refine sum_congr rfl fun g _ => ?_
  rw [term,integral_indicator (patch_meas _ _),slice,integral_map
    measurable_snd.aemeasurable (f g).continuous.aestronglyMeasurable]

variable {ω : Process} {ξ : Measure ℝ} {φ : ℕ → ℕ} {ν : Measure Details} [IsFiniteMeasure ν]

theorem stairs_limit (hw : validLists ω) (hp : properMarks ξ ω) (hφ : StrictMono φ)
    (ha : OnSquares ω φ ν) (d : ℕ) (S : Finset Grid) (f : Grid → C(Details,ℝ)) :
    Tendsto (fun k => ∫ z, stairs d S f z ∂scaled ω (φ k).factorial) atTop
      (𝓝 (∫ z, stairs d S f z ∂volume.prod ν)) := by
  rw [stairs_integral]
  refine (tendsto_finsetSum (f := fun g k => ∫ x, f g x ∂slice d g (scaled ω (φ k).factorial))
    S (fun g _ => ?_)).congr' ?_
  · rw [slice_prod,integral_smul_measure]
    refine ((ha d g (f g)).const_smul (((denom d:ℝ≥0∞)^2)⁻¹).toReal).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (denom d))] with k hk
    rw [slice_scaled hw hp hk,integral_smul_measure]
  · exact .of_forall fun k => by
      have := scaled_local hw (Nat.factorial_pos (φ k))
      exact (stairs_integral d S f).symm

end
end BLBC.Sweep.Local

