import BLBC.Section8.ZoomCells

/-!
# Gradients of the rescaled potentials on true tiles
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


variable {P : Finset Pt} {p : Index} {R : ℕ} {x y q : Pt}
  (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ i ∈ P, i ∈ square)

include hx in
lemma cell_interior (hp : p ∈ pairs P) :
    ∀ᵐ x ∂volume, x ∈ Second.cell P p.1 p.2 → x ∈ interior (Second.cell P p.1 p.2) := by
  have hnull : volume (Second.parametrization P p '' (square \ innerSquare)) = 0 := by
    rw [Second.param_area hx hp,square_boundary,mul_zero]
  have hd : LinearMap.det (Second.edges P p) ≠ 0 := by
    obtain ⟨hi,hj,h⟩ := mem_pairs.mp hp
    have hn := card_pos.mpr ⟨_,hi⟩
    rw [Second.det_edges]
    exact div_ne_zero (sub_ne_zero.mpr (Second.increasing hx _ hi _ hj h).ne') (by positivity)
  have ho : IsOpenMap (Second.parametrization P p) :=
    (isOpenMap_add_left _).comp ((Second.edges P p).isOpenMap_of_finiteDimensional
      ((Second.edges P p).equivOfDetNeZero hd).surjective)
  have hi : IsOpen innerSquare := isOpen_Ioo.prod isOpen_Ioo
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx'
  rw [Second.cell_image hp]
  rintro ⟨u,hu,rfl⟩
  apply interior_maximal (Set.image_mono (show innerSquare ⊆ square from
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)) (ho _ hi)
  exact ⟨u,by by_contra h; exact hx' ⟨u,⟨hu,h⟩,rfl⟩,rfl⟩

lemma raw_blow (P : Finset Pt) (D : SimpleGraph Pt) (v : Pt → Pt) (q : Pt)
    (i : Test) (R : ℕ) (x : Pt) :
    blow i (raw P D v q) R x =
      (R:ℝ)⁻¹ * (P.card * (extension P i (back P.card R q x) - extension P i q)) := rfl

lemma cell_in_polygon (h : x ∈ Second.cell P p.1 p.2) : x ∈ Second.polygon P := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨_,hc.2.1,rfl⟩

include hx hs in
lemma blow_affine (hn : 2 ≤ P.card) (hR : 0 < R)
    (h : x ∈ patchAt P R q p) (h' : y ∈ patchAt P R q p)
    (D : SimpleGraph Pt) (v : Pt → Pt) (i : Test) :
    blow i (raw P D v q) R x - blow i (raw P D v q) R y =
      evalGrad (Second.gradient (test i) p.1 p.2) (x-y) := by
  have he := (extension_exists P i).choose_spec.2 hx hs hn
  have h₁ : back P.card R q x ∈ Second.cell P p.1 p.2 := h
  have h₂ : back P.card R q y ∈ Second.cell P p.1 p.2 := h'
  have hsub : back P.card R q x - back P.card R q y =
      (P.card:ℝ)⁻¹ • ((R:ℝ) • (x-y)) := by
    rw [back,back,atOffset,atOffset,add_sub_add_left_eq_sub,← smul_sub,← smul_sub]
  have hn' : 0 < P.card := by omega
  rw [raw_blow,raw_blow,← mul_sub,← mul_sub,sub_sub_sub_cancel_right,extension,
    ← he (cell_in_polygon (p := p) h₁),← he (cell_in_polygon (p := p) h₂),
    Second.potential_affine hx h₁ h₂,hsub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  field_simp

include hx hs in
lemma blow_slopes (hn : 2 ≤ P.card) (hR : 0 < R)
    (h : back P.card R q x ∈ interior (Second.cell P p.1 p.2))
    (D : SimpleGraph Pt) (v : Pt → Pt) (i : Test) :
    partials (blow i (raw P D v q) R) x = Second.gradient (test i) p.1 p.2 := by
  let g := evalGrad (Second.gradient (test i) p.1 p.2)
  let F := blow i (raw P D v q) R
  have h' : HasFDerivAt F g x := by
    apply (g.hasFDerivAt.add_const (F x - g x)).congr_of_eventuallyEq
    filter_upwards [(back_cont P.card R q).continuousAt.eventually
      (mem_interior_iff_mem_nhds.mp h)] with y hy
    have he := blow_affine hx hs hn hR (p := p) (q := q) (x := y) (y := x) hy
      (show back P.card R q x ∈ Second.cell P p.1 p.2 from interior_subset h) D v i
    rw [map_sub] at he
    unfold F g
    linarith
  change partials F x = _
  simp [partials,h'.fderiv,g,evalGrad_apply]

end
end BLBC.Sweep.Local

