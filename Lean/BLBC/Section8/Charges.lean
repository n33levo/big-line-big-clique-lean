import BLBC.Section8.Payment

/-!
# Expected cost per unit area of the finite localization

A fixed representative is charged with probability at most the
area of the enlarged square divided by n² times the sampling area.
There are at most 3 n² (p+1) / K representatives for n ≥ K.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


variable {P : Finset Pt} {Q : Set Pt} {K p R B Δ : ℕ}
  {m : ProbabilityMeasure Pt}

def expense (Q : Set Pt) (p B Δ : ℕ) := (3:ℝ) * ((p:ℝ)+1) * (volume Q).toReal⁻¹ *
  (B * ((Δ:ℝ)+1))

def price (Q : Set Pt) (K p R B Δ : ℕ) :=
  ((R:ℝ)+2*K)^2 * (expense Q p B Δ / K)

lemma charge_eq (P : Finset Pt) (K p R B Δ : ℕ) (i : Pt) (r : ℕ × ℕ) :
    let u := Second.origin P i (sampleOne (band P (divisions P K) p i r))
    charge P K p R B Δ i r = (zoom P.card u ⁻¹' region 0 (R+2*K)).indicator
      (fun _ => B * ((Δ:ℝ)+1)) := by
  intro u
  funext q
  exact (Set.indicator_comp_right (s := region 0 (R+2*K)) (f := zoom P.card u)
    (g := fun _ => B * ((Δ:ℝ)+1)) (x := q)).symm

lemma charge_int (m : ProbabilityMeasure Pt) (P : Finset Pt) (K p R B Δ : ℕ)
    (i : Pt) (r : ℕ × ℕ) : Integrable (charge P K p R B Δ i r) (m : Measure Pt) := by
  rw [charge_eq]
  exact (integrable_const _).indicator ((region_meas _ _).preimage (zoom_cont _ _).measurable)

lemma charge_bound (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hn : 0 < P.card) (K p R B Δ : ℕ) (i : Pt) (r : ℕ × ℕ) :
    (∫ q, charge P K p R B Δ i r q ∂(m : Measure Pt)) ≤
      (volume Q).toReal⁻¹ * (((P.card:ℝ)^2)⁻¹ * ((R:ℝ)+2*K)^2) * (B * ((Δ:ℝ)+1)) := by
  rw [charge_eq,integral_indicator ((region_meas _ _).preimage (zoom_cont _ _).measurable),
    setIntegral_const,smul_eq_mul,Measure.real_def,hm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hu := zoom_bound hn (Second.origin P i (sampleOne (band P (divisions P K) p i r)))
    Q (region 0 (R+2*K))
  rw [region_volume] at hu
  have h := ENNReal.toReal_mono (by finiteness) hu
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_natCast] at h
  push_cast at h
  exact h

lemma bill_int (m : ProbabilityMeasure Pt) (P : Finset Pt) (K p R B Δ : ℕ) :
    Integrable (bill P K p R B Δ) (m : Measure Pt) :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => charge_int _ _ _ _ _ _ _ _ _

lemma tag_bound (p : ℕ) (hK : 0 < K) (hn : K ≤ P.card) :
    ((tags (divisions P K) p).card : ℝ) ≤ 3 * P.card / (K:ℝ) * (p+1:ℝ) := by
  simp only [tags,Finset.card_product,Finset.card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have h : (divisions P K + 1)*K ≤ 3*P.card := by
    unfold divisions
    rw [Nat.add_mul,Nat.add_mul]
    have := Nat.div_mul_le_self P.card K
    omega
  exact_mod_cast h

theorem bill_bound (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hK : 0 < K) (hn : K ≤ P.card) (p R B Δ : ℕ) :
    (∫ q, bill P K p R B Δ q ∂(m : Measure Pt)) ≤ price Q K p R B Δ := by
  have hn' := hK.trans_le hn
  let c := (volume Q).toReal⁻¹ * (((P.card:ℝ)^2)⁻¹ * ((R:ℝ)+2*K)^2) * (B * ((Δ:ℝ)+1))
  have hi (i : Pt) := integrable_finsetSum (tags (divisions P K) p)
    (fun r _ => charge_int m P K p R B Δ i r)
  unfold bill
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine le_trans (b := ∑ _ ∈ P, ∑ _ ∈ tags (divisions P K) p, c) ?_ ?_
  · apply sum_le_sum
    intro i _
    rw [integral_finsetSum _ (fun r _ => charge_int m P K p R B Δ i r)]
    exact sum_le_sum fun r _ => charge_bound hm hv hn' _ _ _ _ _ _ _
  simp only [sum_const,nsmul_eq_mul]
  have hc : 0 ≤ c := by unfold c; positivity
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (tag_bound p hK hn) hc) (Nat.cast_nonneg P.card)) ?_
  apply le_of_eq
  unfold c price expense
  field_simp

end
end BLBC.Sweep.Local

