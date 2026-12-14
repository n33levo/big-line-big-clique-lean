import BLBC.Section8.LocalFormulas

/-!
# Affine cuts at physical sites

The lower cut misses all labels and represents the strict prefix
of a carrier of the tile. Its normalized weighted count differs
from the blown-down potential by at most L ‖f‖ / R.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


open BoundedContinuousFunction

def trueSum (P : Finset Pt) (l : Pt) (f : ℝ → ℝ) :=
  ∑ k ∈ belowCut P l, f (Prod.fst k)

lemma carrier_exists (P : Finset Pt) (x : Pt) :
    ∃ l, avoids P l ∧ (InjOn Prod.fst (P : Set Pt) → 2 ≤ P.card → x ∈ Second.polygon P →
      ∃ i j, x ∈ Second.cell P i j ∧ belowCut P l = below P i j) := by
  by_cases h : InjOn Prod.fst (P : Set Pt) ∧ 2 ≤ P.card ∧ x ∈ Second.polygon P
  · obtain ⟨i,j,hij⟩ := (Second.tiling h.1 h.2.1 _).mp h.2.2
    obtain ⟨l,hl,he⟩ := realize_below P i j
    exact ⟨l,hl,fun _ _ _ => ⟨i,j,hij,he⟩⟩
  · obtain ⟨l,hl,_⟩ := realize_below P 0 0
    exact ⟨l,hl,fun hx hn he => (h ⟨hx,hn,he⟩).elim⟩

def carrier (P : Finset Pt) (x : Pt) := (carrier_exists P x).choose

lemma carrier_avoids (P : Finset Pt) (x : Pt) : avoids P (carrier P x) :=
  (carrier_exists P x).choose_spec.1

def cut (P : Finset Pt) (q : Pt) (R : ℕ) (u : Pt) := carrier P (back P.card R q u)

def centered (P : Finset Pt) (q : Pt) (i : Test) (R : ℕ) (l : Pt) :=
  (trueSum P l (test i) - P.card * extension P i q) / R

def gainAt (P : Finset Pt) (q : Pt) (i : Test) (R : ℕ) (u : Pt) :=
  centered P q i R (cut P q R u)

variable {P : Finset Pt} {x : Pt} {L R : ℕ}

lemma carrier_sum (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square)
    (hn : 2 ≤ P.card) (hl : LineBound P L) (h : x ∈ Second.polygon P) (i : Test) :
    |extension P i x - trueSum P (carrier P x) (test i) / P.card| ≤ L * ‖test i‖ / P.card := by
  obtain ⟨a,b,hc,he⟩ := (carrier_exists P x).choose_spec.2 hx hn h
  rw [extension,← (extension_exists P i).choose_spec.2 hx hs hn h,trueSum,carrier,he]
  exact Second.potential_mark hx hs hl hc _ (norm_nonneg _) (fun r _ => norm_coe_le_norm _ _)

lemma gain_error (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square)
    (hn : 2 ≤ P.card) (hl : LineBound P L) (D : SimpleGraph Pt) (v : Pt → Pt)
    (q : Pt) (i : Test) (R : ℕ) (u : Pt) (h : back P.card R q u ∈ Second.polygon P) :
    dist (blow i (raw P D v q) R u) (gainAt P q i R u) ≤ L * ‖test i‖ / R := by
  have hn' : 0 < P.card := by omega
  have hp : (0:ℝ) < P.card := by positivity
  have he := mul_le_mul_of_nonneg_left (carrier_sum hx hs hn hl h i) hp.le
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,mul_div_cancel₀ _ hp.ne',
    mul_div_cancel₀ _ hp.ne'] at he
  rw [raw_blow,gainAt,centered,cut,Real.dist_eq,← div_eq_inv_mul,← sub_div,
    mul_sub,sub_sub_sub_cancel_right,abs_div,abs_of_nonneg (Nat.cast_nonneg R : (0:ℝ) ≤ R)]
  exact div_le_div_of_nonneg_right he (Nat.cast_nonneg _)

lemma strict_gain (hx : InjOn Prod.fst (P : Set Pt)) {q a b : Pt} {i : Probe}
    (hR : 0 < R) (h : centered P q (.inl i) R a < centered P q (.inl i) R b) :
    ∃ k ∈ P, k.1 ∈ tsupport (⇑(probe i)) ∧ lineHeight a k.1 < lineHeight b k.1 := by
  unfold centered at h
  have ht := (sub_lt_sub_iff_right _).mp ((div_lt_div_iff_of_pos_right
    (by positivity : (0:ℝ) < R)).mp h)
  change trueSum P a (probe i) < trueSum P b (probe i) at ht
  by_contra! hn
  apply ht.not_ge
  unfold trueSum belowCut
  rw [sum_filter,sum_filter]
  apply sum_le_sum
  intro k hk
  rw [X_true hx]
  by_cases hzero : probe i k.1 = 0
  · simp [hzero]
  have he := hn k hk (subset_tsupport _ hzero)
  by_cases hy : k.2 < lineHeight b k.1
  · rw [ite_eq_left hy,ite_eq_left (hy.trans_le he)]
  · rw [ite_eq_right hy]
    split
    · exact (probe_mem _ _).1
    · exact le_rfl

end
end BLBC.Sweep.Local

