import BLBC.Section8.ZoomSlopes

/-!
# The exact Jacobian sum at each finite scale
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


def ratio (i j : Test) (p : Index) :=
  wedge (test i) (test j) p.1.1 p.2.1 / spread p

variable {P : Finset Pt} {p : Index} {R : ℕ} {q : Pt}
  (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ i ∈ P, i ∈ square)

lemma patchAt_compact (hp : p ∈ pairs P) (hR : 0 < R) (q : Pt) :
    IsCompact (patchAt P R q p) := by
  have hn : 0 < P.card := card_pos.mpr ⟨_,(mem_pairs.mp hp).1⟩
  have hR' : (R:ℝ) ≠ 0 := by positivity
  let f : Pt → Pt := fun x => (R:ℝ)⁻¹ • zoom P.card x q
  have he : patchAt P R q p = f '' Second.cell P p.1 p.2 := by
    ext x
    constructor
    · intro h
      exact ⟨back P.card R q x,h,by unfold f; rw [back,zoom_offset hn,inv_smul_smul₀ hR']⟩
    · rintro ⟨y,hy,rfl⟩
      change atOffset P.card q ((R:ℝ) • ((R:ℝ)⁻¹ • zoom P.card y q)) ∈ Second.cell P p.1 p.2
      rwa [smul_inv_smul₀ hR',offset_zoom hn]
  rw [he]
  exact (Second.cell_compact hp).image (by unfold f zoom; fun_prop)

include hx in
lemma patchAt_ae (hp : p ∈ pairs P) (hR : 0 < R) (q : Pt) :
    ∀ᵐ x ∂volume, x ∈ patchAt P R q p →
      back P.card R q x ∈ interior (Second.cell P p.1 p.2) ∧
      ∀ l : Index, x ∈ patchAt P R q l → p = l := by
  have hn : 0 < P.card := card_pos.mpr ⟨_,(mem_pairs.mp hp).1⟩
  filter_upwards [back_ae hn hR q (cell_interior hx hp),
    back_ae hn hR q (Second.exclusive_ae hx hp)] with x ha hb he
  exact ⟨ha he,hb he⟩

include hx hs in
theorem zoom_sum (hn : 2 ≤ P.card) (hR : 0 < R) {φ : Pt → ℝ} (hc : Continuous φ)
    (hu : ∀ x, φ x ≠ 0 → back P.card R q x ∈ Second.polygon P)
    (D : SimpleGraph Pt) (v : Pt → Pt) (i j : Test) :
    Jacobian.pairing φ (blow i (raw P D v q) R) (blow j (raw P D v q) R) =
      ∑ p ∈ pairs P, (∫ x in patchAt P R q p, φ x) * ratio i j p := by
  let w := fun p => (patchAt P R q p).indicator (fun x => φ x * ratio i j p)
  have hi : ∀ p ∈ pairs P, Integrable (w p) volume := fun p hp =>
    ((hc.mul continuous_const).continuousOn.integrableOn_compact
      (patchAt_compact hp hR q)).integrable_indicator (patchAt_meas hp q R)
  have hall : ∀ᵐ x ∂volume, ∀ p ∈ pairs P, x ∈ patchAt P R q p →
      back P.card R q x ∈ interior (Second.cell P p.1 p.2) ∧
      ∀ l : Index, x ∈ patchAt P R q l → p = l :=
    (ae_ball_iff (pairs P).countable_toSet).mpr fun _ hp => patchAt_ae hx hp hR q
  calc
    _ = ∫ x, ∑ p ∈ pairs P, w p x := by
      apply integral_congr_ae
      filter_upwards [hall] with x h
      by_cases he : back P.card R q x ∈ Second.polygon P
      · obtain ⟨a,b,ht⟩ := (Second.tiling hx hn _).mp he
        have hp := ht.choose_spec.1.1
        obtain ⟨hb,hu'⟩ := h (a,b) hp ht
        rw [sum_eq_single_of_mem (a,b) hp,blow_slopes hx hs hn hR hb,
          blow_slopes hx hs hn hR hb]
        · rw [Second.gradient,Second.gradient,det2_tileGrad
            (Second.increasing hx _ (mem_pairs.mp hp).1 _ (mem_pairs.mp hp).2.1 (mem_pairs.mp hp).2.2)]
          exact (Set.indicator_of_mem (show x ∈ patchAt P R q (a,b) from ht)
            (fun y => φ y * ratio i j (a,b))).symm
        exact fun l _ ne => Set.indicator_of_notMem (fun hl => ne (hu' l hl).symm) _
      · rw [not_ne_iff.mp (mt (hu x) he),zero_mul]
        symm
        apply Finset.sum_eq_zero
        intro p _
        apply Set.indicator_of_notMem
        exact fun h' => he (cell_in_polygon (p := p) (x := back P.card R q x) h')
    _ = _ := by
      rw [integral_finsetSum _ hi]
      exact sum_congr rfl fun p hp => by
        rw [← integral_mul_const,← integral_indicator (patchAt_meas hp q R)]

end
end BLBC.Sweep.Local

