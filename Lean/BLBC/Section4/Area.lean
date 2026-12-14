import BLBC.Section4.Triangle
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Area and integration over the closed tiles
-/
namespace BLBC.Sweep
open Classical Finset MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal
noncomputable section

variable {P : Finset Pt} {i j : Pt} {p : Pt × Pt}

def square : Set Pt := Set.Icc 0 1 ×ˢ Set.Icc 0 1
def innerSquare : Set Pt := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1

lemma square_compact : IsCompact square := isCompact_Icc.prod isCompact_Icc
lemma square_area : volume square = 1 := by
  rw [square,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
  simp

lemma square_boundary : volume (square \ innerSquare) = 0 := by
  have hs : innerSquare ⊆ square := Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hi : volume innerSquare = 1 := by
    simp [innerSquare,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]
  rw [measure_sdiff hs (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet
    (by simp [hi]),square_area,hi,tsub_self]

def edges (P : Finset Pt) (p : Pt × Pt) : Pt →ₗ[ℝ] Pt :=
  Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![1 / P.card, 1 / P.card; R P p.1 / P.card, R P p.2 / P.card]

def parametrization (P : Finset Pt) (p : Pt × Pt) (x : Pt) : Pt :=
  massPoint P (coeff P p.1 p.2 0 0) + edges P p x

lemma det_edges (P : Finset Pt) (p : Pt × Pt) :
    LinearMap.det (edges P p) = (R P p.2 - R P p.1) / (P.card:ℝ)^2 := by
  rw [edges,LinearMap.det_toLin,Matrix.det_fin_two_of]
  ring

lemma param_continuous (P : Finset Pt) (p : Pt × Pt) : Continuous (parametrization P p) :=
  continuous_const.add (edges P p).continuous_of_finiteDimensional

lemma param_eq (hp : p ∈ pairs P) {x : Pt} (hx : x ∈ square) :
    parametrization P p x = massPoint P (coeff P p.1 p.2 x.1 x.2) := by
  obtain ⟨hi,hj,hij⟩ := mem_pairs.mp hp
  have hne : p.2 ≠ p.1 := fun h => hij.ne (congrArg (X P) h.symm)
  rw [(coeff_tile hp hx.1 hx.2).param]
  have he : coeff P p.1 p.2 x.1 x.2 p.1 = x.1 := by simp [coeff]
  have he' : coeff P p.1 p.2 x.1 x.2 p.2 = x.2 := by simp [coeff,hne]
  rw [he,he',parametrization,edges,Matrix.toLin_finTwoProd_apply]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

lemma tile_image (hp : p ∈ pairs P) :
    tile P p.1 p.2 = parametrization P p '' square := by
  ext z
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨hi,hj,_⟩ := mem_pairs.mp hp
    have hx : (c p.1,c p.2) ∈ square := ⟨hc.2.1 _ hi,hc.2.1 _ hj⟩
    refine ⟨_,hx,?_⟩
    rw [param_eq hp hx]
    exact Prod.ext (congrArg (· / (P.card:ℝ)) (sum_congr rfl fun _ hk => (hc.coeff_eq hk).symm))
      (congrArg (· / (P.card:ℝ)) (sum_congr rfl fun k hk => congrArg
        (· * R P k) (hc.coeff_eq hk).symm))
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,coeff_tile hp hx.1 hx.2,(param_eq hp hx).symm⟩

lemma param_area (hp : p ∈ pairs P) (S : Set Pt) :
    volume (parametrization P p '' S) =
      ENNReal.ofReal ((R P p.2 - R P p.1) / (P.card:ℝ)^2) * volume S := by
  have hr := R_strict (mem_pairs.mp hp).1 (mem_pairs.mp hp).2.2
  let _ : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  change volume (((fun x => massPoint P (coeff P p.1 p.2 0 0) + x) ∘ edges P p) '' S) = _
  rw [Set.image_comp,Set.image_add_left,measure_preimage_add,Measure.addHaar_image_linearMap,
    det_edges,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg _))]

theorem tile_area (hp : p ∈ pairs P) :
    volume.real (tile P p.1 p.2) = (R P p.2 - R P p.1) / (P.card:ℝ)^2 := by
  have hr := R_strict (mem_pairs.mp hp).1 (mem_pairs.mp hp).2.2
  rw [Measure.real_def,tile_image hp,param_area hp,square_area,mul_one,
    ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg _))]

lemma tile_compact (hp : p ∈ pairs P) : IsCompact (tile P p.1 p.2) :=
  tile_image hp ▸ square_compact.image (param_continuous P p)

lemma union_tiles (hn : 2 ≤ P.card) :
    zonogon P = ⋃ p ∈ pairs P, tile P p.1 p.2 := by
  ext x
  rw [tiling hn]
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i,j,c,hc,he⟩
    exact ⟨(i,j),hc.1,c,hc,he⟩
  · rintro ⟨p,_,hx⟩
    exact ⟨_,_,hx⟩

lemma zonogon_measurable (hn : 2 ≤ P.card) : MeasurableSet (zonogon P) := by
  rw [union_tiles hn]
  exact Finset.measurableSet_biUnion _ fun _ h => (tile_compact h).measurableSet

lemma zonogon_subset (P : Finset Pt) : zonogon P ⊆ square := by
  rintro _ ⟨c,hc,rfl⟩
  obtain ⟨h₁,h₂⟩ := mass_bounds hc
  have h₃ : 0 ≤ height P c := sum_nonneg fun k hk => mul_nonneg (hc _ hk).1 (R_pos hk).le
  have h₄ : height P c ≤ ∑ k ∈ P, c k :=
    sum_le_sum fun k hk => mul_le_of_le_one_right (hc _ hk).1 (R_le hk)
  by_cases hn : P.card = 0
  · simp [square,massPoint,hn]
  have hp : 0 < (P.card:ℝ) := by positivity
  exact ⟨⟨div_nonneg h₁ hp.le,(div_le_one hp).mpr h₂⟩,
    div_nonneg h₃ hp.le,(div_le_one hp).mpr (h₄.trans h₂)⟩

lemma exclusive_ae (hp : p ∈ pairs P) :
    ∀ᵐ x ∂volume, x ∈ tile P p.1 p.2 → ∀ q : Pt × Pt, x ∈ tile P q.1 q.2 → p = q := by
  have hnull : volume (parametrization P p '' (square \ innerSquare)) = 0 := by
    rw [param_area hp,square_boundary,mul_zero]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  rw [tile_image hp]
  rintro ⟨u,hu,rfl⟩ q ⟨d,hd,he⟩
  have hi : u ∈ innerSquare := by
    by_contra h
    exact hx ⟨u,⟨hu,h⟩,rfl⟩
  have hne : p.2 ≠ p.1 := fun h => (mem_pairs.mp hp).2.2.ne (congrArg (X P) h.symm)
  exact (coeff_tile hp hu.1 hu.2).exclusive hd ((param_eq hp hu).symm.trans he.symm)
    (by simpa [coeff] using hi.1) (by simpa [coeff,hne] using hi.2)

theorem integral_tiles (hn : 2 ≤ P.card) (f : Pt → ℝ) (hf : Continuous f) :
    (∫ x in zonogon P, f x) = ∑ p ∈ pairs P, ∫ x in tile P p.1 p.2, f x := by
  have he : ∀ᵐ x ∂volume, ∀ p ∈ pairs P,
      x ∈ tile P p.1 p.2 → ∀ q : Pt × Pt, x ∈ tile P q.1 q.2 → p = q :=
    (ae_ball_iff (pairs P).countable_toSet).mpr fun _ h => exclusive_ae h
  rw [← integral_indicator (zonogon_measurable hn)]
  let g := fun p : Pt × Pt => Set.indicator (tile P p.1 p.2) f
  have hg : ∀ p ∈ pairs P, Integrable (g p) volume := fun _ hp =>
    (hf.continuousOn.integrableOn_compact (tile_compact hp)).integrable_indicator
      (tile_compact hp).measurableSet
  calc
    _ = ∫ x, ∑ p ∈ pairs P, g p x := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      by_cases h : x ∈ zonogon P
      · rw [Set.indicator_of_mem h]
        obtain ⟨i,j,ht⟩ := (tiling hn _).mp h
        have hp := ht.choose_spec.1.1
        rw [sum_eq_single_of_mem (i,j) hp]
        · exact (Set.indicator_of_mem ht f).symm
        intro q _ hne
        exact Set.indicator_of_notMem (fun hq => hne (hx _ hp ht q hq).symm) f
      · rw [Set.indicator_of_notMem h]
        exact (sum_eq_zero fun q _ => Set.indicator_of_notMem
          (fun hq => h ((tiling hn _).mpr ⟨q.1,q.2,hq⟩)) f).symm
    _ = _ := by
      rw [integral_finsetSum _ hg]
      exact sum_congr rfl fun p hp => integral_indicator (tile_compact hp).measurableSet

end
end BLBC.Sweep
