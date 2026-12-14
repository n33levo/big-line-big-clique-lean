import BLBC.Section8.Center

/-!
# First moments of local counts
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Set Metric Filter Topology Second Finset
open scoped ENNReal
noncomputable section

abbrev Index := Pt × Pt

def site (P : Finset Pt) (q : Pt) (i : Index) := zoom P.card (origin P i.1 i.2) q
def hits (P : Finset Pt) (S : Finset Index) (E : Set Pt) (q : Pt) :=
  S.filter fun i => site P q i ∈ E
def count (P : Finset Pt) (S : Finset Index) (E : Set Pt) (q : Pt) : ℝ≥0∞ :=
  ((hits P S E q).card : ℝ≥0∞)
def deletions (P : Finset Pt) (D : SimpleGraph Pt) :=
  (pairs P).filter (fun i => D.Adj i.1 i.2)

variable {P : Finset Pt} {S : Finset Index} {Q E : Set Pt} {Δ : ℕ} {D : SimpleGraph Pt}

lemma count_eq (P : Finset Pt) (S : Finset Index) (E : Set Pt) (q : Pt) :
    count P S E q = ∑ i ∈ S, (zoom P.card (origin P i.1 i.2) ⁻¹' E).indicator 1 q := by
  unfold count hits
  rw [Finset.card_filter]
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : zoom P.card (origin P i.1 i.2) q ∈ E <;> simp [site,h]

lemma count_meas (P : Finset Pt) (S : Finset Index) (he : MeasurableSet E) :
    Measurable (count P S E) := by
  simp_rw [show count P S E = _ from funext (count_eq P S E)]
  exact Finset.measurable_fun_sum _ (fun i _ =>
    measurable_one.indicator (he.preimage (zoom_cont _ _).measurable))

lemma expected_count (P : Finset Pt) (S : Finset Index) (Q : Set Pt) (he : MeasurableSet E) :
    (∫⁻ q, count P S E q ∂centers Q) =
      ∑ i ∈ S, centers Q (zoom P.card (origin P i.1 i.2) ⁻¹' E) := by
  simp_rw [count_eq]
  rw [lintegral_finsetSum S (fun i _ =>
    measurable_one.indicator (he.preimage (zoom_cont _ _).measurable))]
  exact sum_congr rfl fun _ _ => lintegral_indicator_one (he.preimage (zoom_cont _ _).measurable)

theorem moment (S : Finset Index) (Q : Set Pt) (hn : 0 < P.card) (he : MeasurableSet E) :
    (∫⁻ q, count P S E q ∂centers Q) ≤
      (S.card:ℝ≥0∞) * ((P.card:ℝ≥0∞)^2)⁻¹ * ((volume Q)⁻¹ * volume E) := by
  rw [expected_count _ _ Q he]
  refine (sum_le_sum (fun i _ => zoom_bound hn (origin P i.1 i.2) Q E)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ac_rfl)

theorem uniform_count (Q : Set Pt) (hn : 0 < P.card) (hs : S ⊆ pairs P) (he : MeasurableSet E) :
    (∫⁻ q, count P S E q ∂centers Q) ≤ (volume Q)⁻¹ * volume E := by
  have h : S.card ≤ P.card ^ 2 := by
    rw [sq,← Finset.card_product]
    exact card_le_card (hs.trans (filter_subset _ _))
  have h' : (S.card:ℝ≥0∞) ≤ (P.card:ℝ≥0∞)^2 := by exact_mod_cast h
  refine (moment _ Q hn he).trans ?_
  exact mul_le_of_le_one_left' ((mul_le_mul_left h' _).trans
    (ENNReal.mul_inv_le_one _))

lemma deleted_card (hd : DegBound P D Δ) : (deletions P D).card ≤ Δ * P.card := by
  apply (card_le_mul_card_image (f := Prod.fst) _ Δ ?_).trans
  · exact Nat.mul_le_mul_left _ (card_le_card (by
      intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact (mem_pairs.mp (mem_filter.mp hp).1).1))
  intro i hi
  have hi' : i ∈ P := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact (mem_pairs.mp (mem_filter.mp hp).1).1
  let T := P.filter (fun j => D.Adj i j)
  have ht := hd i hi' T (filter_subset _ _) (fun j hj => (mem_filter.mp hj).2)
  refine (card_le_card_of_injOn Prod.snd ?_ ?_).trans ht
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,hA⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_pairs.mp hp).2.1,he ▸ hA⟩
  · exact fun _ hp _ hq he => Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he

theorem deleted_moment (Q : Set Pt) (hn : 0 < P.card) (hd : DegBound P D Δ)
    (he : MeasurableSet E) :
    (∫⁻ q, count P (deletions P D) E q ∂centers Q) ≤
      (Δ:ℝ≥0∞) * (P.card:ℝ≥0∞)⁻¹ * ((volume Q)⁻¹ * volume E) := by
  refine (moment _ Q hn he).trans ?_
  have hv : (P.card:ℝ≥0∞) ≠ 0 := by positivity
  have h : ((deletions P D).card:ℝ≥0∞) ≤ (Δ:ℝ≥0∞)*P.card := by exact_mod_cast deleted_card hd
  refine mul_le_mul_left ((mul_le_mul_left h _).trans ?_) _
  rw [ENNReal.inv_pow,sq,mul_assoc,← mul_assoc (P.card:ℝ≥0∞),
    ENNReal.mul_inv_cancel hv (by finiteness),one_mul]

end
end BLBC.Sweep.Local
