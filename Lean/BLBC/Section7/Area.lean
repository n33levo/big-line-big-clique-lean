import BLBC.Section7.Tiling

/-!
# Physical area and integration on the cells of the second sweep
-/
namespace BLBC.Sweep.Second
open Classical Finset MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal
noncomputable section

variable {P : Finset Pt} {i j : Pt} {p : Pt × Pt} {c : Pt → ℝ}

lemma cell_formula (hc : OnTile P i j c) :
    point P c = point P (coeff P i j 0 0) +
      c i • ((1:ℝ) / P.card, Prod.fst i / P.card) + c j • ((1:ℝ) / P.card, Prod.fst j / P.card) := by
  have hd := coeff_tile hc.1 (a := 0) (b := 0) (by simp) (by simp)
  have hx := hc.diff hd (fun _ => 1)
  have hy := hc.diff hd Prod.fst
  have hi : coeff P i j 0 0 i = 0 := by simp [coeff]
  have hj : coeff P i j 0 0 j = 0 := by simp [coeff]
  simp only [hi,hj,sub_zero,mul_one] at hx hy
  ext <;> simp only [point,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] <;> [linear_combination (1/(P.card:ℝ))*hx; linear_combination (1/(P.card:ℝ))*hy]

def edges (P : Finset Pt) (p : Pt × Pt) : Pt →ₗ[ℝ] Pt :=
  Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![1 / P.card, 1 / P.card; Prod.fst p.1 / P.card, Prod.fst p.2 / P.card]

def parametrization (P : Finset Pt) (p : Pt × Pt) (x : Pt) : Pt :=
  point P (coeff P p.1 p.2 0 0) + edges P p x

lemma det_edges (P : Finset Pt) (p : Pt × Pt) :
    LinearMap.det (edges P p) = (Prod.fst p.2 - Prod.fst p.1) / (P.card:ℝ)^2 := by
  rw [edges,LinearMap.det_toLin,Matrix.det_fin_two_of]
  ring

lemma param_continuous (P : Finset Pt) (p : Pt × Pt) : Continuous (parametrization P p) :=
  continuous_const.add (edges P p).continuous_of_finiteDimensional

lemma param_eq (hp : p ∈ pairs P) {x : Pt} (hx : x ∈ square) :
    parametrization P p x = point P (coeff P p.1 p.2 x.1 x.2) := by
  obtain ⟨hi,hj,hij⟩ := mem_pairs.mp hp
  have hne : p.2 ≠ p.1 := fun h => hij.ne (congrArg (X P) h.symm)
  rw [cell_formula (coeff_tile hp hx.1 hx.2)]
  have he : coeff P p.1 p.2 x.1 x.2 p.1 = x.1 := by simp [coeff]
  have he' : coeff P p.1 p.2 x.1 x.2 p.2 = x.2 := by simp [coeff,hne]
  rw [he,he',parametrization,edges,Matrix.toLin_finTwoProd_apply]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

lemma cell_image (hp : p ∈ pairs P) :
    cell P p.1 p.2 = parametrization P p '' square := by
  ext z
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨hi,hj,_⟩ := mem_pairs.mp hp
    have hx : (c p.1,c p.2) ∈ square := ⟨hc.2.1 _ hi,hc.2.1 _ hj⟩
    refine ⟨_,hx,?_⟩
    rw [param_eq hp hx]
    exact Prod.ext (congrArg (· / (P.card:ℝ)) (sum_congr rfl fun _ hk => (hc.coeff_eq hk).symm))
      (congrArg (· / (P.card:ℝ)) (sum_congr rfl fun k hk => congrArg
        (· * Prod.fst k) (hc.coeff_eq hk).symm))
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,coeff_tile hp hx.1 hx.2,(param_eq hp hx).symm⟩

variable (hi₀ : Set.InjOn Prod.fst (P : Set Pt))
include hi₀

lemma param_area (hp : p ∈ pairs P) (S : Set Pt) :
    volume (parametrization P p '' S) =
      ENNReal.ofReal ((Prod.fst p.2 - Prod.fst p.1) / (P.card:ℝ)^2) * volume S := by
  have hr := increasing hi₀ _ (mem_pairs.mp hp).1 _ (mem_pairs.mp hp).2.1 (mem_pairs.mp hp).2.2
  let _ : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  change volume (((fun x => point P (coeff P p.1 p.2 0 0) + x) ∘ edges P p) '' S) = _
  rw [Set.image_comp,Set.image_add_left,measure_preimage_add,Measure.addHaar_image_linearMap,
    det_edges,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg _))]

theorem cell_area (hp : p ∈ pairs P) :
    volume.real (cell P p.1 p.2) = (Prod.fst p.2 - Prod.fst p.1) / (P.card:ℝ)^2 := by
  have hr := increasing hi₀ _ (mem_pairs.mp hp).1 _ (mem_pairs.mp hp).2.1 (mem_pairs.mp hp).2.2
  rw [Measure.real_def,cell_image hp,param_area hi₀ hp,square_area,mul_one,
    ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg _))]

omit hi₀ in
lemma cell_compact (hp : p ∈ pairs P) : IsCompact (cell P p.1 p.2) :=
  cell_image hp ▸ square_compact.image (param_continuous P p)

lemma union_cells (hn : 2 ≤ P.card) :
    polygon P = ⋃ p ∈ pairs P, cell P p.1 p.2 := by
  ext x
  rw [tiling hi₀ hn]
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i,j,c,hc,he⟩
    exact ⟨(i,j),hc.1,c,hc,he⟩
  · rintro ⟨p,_,hx⟩
    exact ⟨_,_,hx⟩

lemma polygon_measurable (hn : 2 ≤ P.card) : MeasurableSet (polygon P) := by
  rw [union_cells hi₀ hn]
  exact Finset.measurableSet_biUnion _ fun _ h => (cell_compact h).measurableSet

lemma exclusive_ae (hp : p ∈ pairs P) :
    ∀ᵐ x ∂volume, x ∈ cell P p.1 p.2 → ∀ q : Pt × Pt, x ∈ cell P q.1 q.2 → p = q := by
  have hnull : volume (parametrization P p '' (square \ innerSquare)) = 0 := by
    rw [param_area hi₀ hp,square_boundary,mul_zero]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  rw [cell_image hp]
  rintro ⟨u,hu,rfl⟩ q ⟨d,hd,he⟩
  have hi : u ∈ innerSquare := by
    by_contra h
    exact hx ⟨u,⟨hu,h⟩,rfl⟩
  have hne : p.2 ≠ p.1 := fun h => (mem_pairs.mp hp).2.2.ne (congrArg (X P) h.symm)
  exact exclusive hi₀ (coeff_tile hp hu.1 hu.2) hd ((param_eq hp hu).symm.trans he.symm)
    (by simpa [coeff] using hi.1) (by simpa [coeff,hne] using hi.2)

theorem integral_cells (hn : 2 ≤ P.card) (f : Pt → ℝ) (hf : Continuous f) :
    (∫ x in polygon P, f x) = ∑ p ∈ pairs P, ∫ x in cell P p.1 p.2, f x := by
  have he : ∀ᵐ x ∂volume, ∀ p ∈ pairs P,
      x ∈ cell P p.1 p.2 → ∀ q : Pt × Pt, x ∈ cell P q.1 q.2 → p = q :=
    (ae_ball_iff (pairs P).countable_toSet).mpr fun _ h => exclusive_ae hi₀ h
  rw [← integral_indicator (polygon_measurable hi₀ hn)]
  let g := fun p : Pt × Pt => Set.indicator (cell P p.1 p.2) f
  have hg : ∀ p ∈ pairs P, Integrable (g p) volume := fun _ hp =>
    (hf.continuousOn.integrableOn_compact (cell_compact hp)).integrable_indicator
      (cell_compact hp).measurableSet
  calc
    _ = ∫ x, ∑ p ∈ pairs P, g p x := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      by_cases h : x ∈ polygon P
      · rw [Set.indicator_of_mem h]
        obtain ⟨i,j,ht⟩ := (tiling hi₀ hn _).mp h
        have hp := ht.choose_spec.1.1
        rw [sum_eq_single_of_mem (i,j) hp]
        · exact (Set.indicator_of_mem ht f).symm
        intro q _ hne
        exact Set.indicator_of_notMem (fun hq => hne (hx _ hp ht q hq).symm) f
      · rw [Set.indicator_of_notMem h]
        exact (sum_eq_zero fun q _ => Set.indicator_of_notMem
          (fun hq => h ((tiling hi₀ hn _).mpr ⟨q.1,q.2,hq⟩)) f).symm
    _ = _ := by
      rw [integral_finsetSum _ hg]
      exact sum_congr rfl fun p hp => integral_indicator (cell_compact hp).measurableSet

end
end BLBC.Sweep.Second
