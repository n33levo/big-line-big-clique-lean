import BLBC.Section4.Lower

/-!
# Submitted version, page 9, Lemma 5.1

Use zero-based groups, with last index m. At a level u the outstanding
interval starts at l. Each completed interval is counted at its right
endpoint. Integration of these counts gives the weighted bound even if
individual discrepancies are negative.
-/
noncomputable section
namespace BLBC.Submission
open Finset Classical MeasureTheory

private def block (a b c : ℝ) : ℝ → ℝ := (Set.Ioc a b).indicator fun _ => c

private lemma block_int (a b c : ℝ) : Integrable (block a b c) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))

private lemma block_area (a b c : ℝ) :
    (∫ u, block a b c u) = max (b-a) 0 * c := by
  rw [block, integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc,
    smul_eq_mul]

private lemma at_level {m : ℕ} {s d : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hi : ∀ l r, l ≤ r → r ≤ m+1 → ∑ i ∈ Ico l r, d i ≤ C) (u : ℝ) :
    (∑ i ∈ range (m+1), block 0 (s i) (d i) u) ≤
      (∑ i ∈ range m, block (s (i+1)) (s i) C u) + block 0 (s m) C u := by
  have aux (n : ℕ) (hn : n ≤ m) : ∃ l ≤ n, (u ∉ Set.Ioc 0 (s n) → l = n) ∧
      (∑ i ∈ range n, block 0 (s i) (d i) u) ≤
        (∑ i ∈ range n, block (s (i+1)) (s i) C u) + ∑ i ∈ Ico l n, d i := by
    induction n with
    | zero => exact ⟨0, le_rfl, fun _ => rfl, by simp⟩
    | succ n ih =>
      obtain ⟨l,hl,hem,h⟩ := ih (by omega)
      rw [sum_range_succ, sum_range_succ]
      by_cases hu : u ∈ Set.Ioc 0 (s n)
      · rw [block, Set.indicator_of_mem hu]
        by_cases hv : u ∈ Set.Ioc 0 (s (n+1))
        · refine ⟨l, by omega, fun e => (e hv).elim, ?_⟩
          have hne : u ∉ Set.Ioc (s (n+1)) (s n) := fun e => not_lt.mpr hv.2 e.1
          rw [show block _ _ C u = 0 from Set.indicator_of_notMem hne _, add_zero,
            sum_Ico_succ_top hl, ← add_assoc]
          exact add_le_add_left h _
        · have he : u ∈ Set.Ioc (s (n+1)) (s n) :=
            ⟨lt_of_not_ge (fun h => hv ⟨hu.1,h⟩), hu.2⟩
          refine ⟨n+1,le_rfl,fun _ => rfl,?_⟩
          rw [show block _ _ C u = C from Set.indicator_of_mem he _, Ico_self, sum_empty, add_zero]
          have hh := hi l (n+1) (by omega) (by omega)
          rw [sum_Ico_succ_top hl] at hh
          linarith
      · specialize hem hu
        subst l
        refine ⟨n+1,le_rfl,fun _ => rfl,?_⟩
        rw [Ico_self,sum_empty,add_zero] at h
        rw [block, Set.indicator_of_notMem hu, Ico_self,sum_empty,add_zero,add_zero]
        exact h.trans (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => hc) _))
  obtain ⟨l,hl,hem,h⟩ := aux m le_rfl
  rw [sum_range_succ]
  by_cases hu : u ∈ Set.Ioc 0 (s m)
  · have hh := hi l (m+1) (by omega) le_rfl
    rw [sum_Ico_succ_top hl] at hh
    simp only [block, Set.indicator_of_mem hu] at *
    linarith
  · specialize hem hu
    subst l
    rw [Ico_self,sum_empty,add_zero] at h
    simpa only [block, Set.indicator_of_notMem hu,add_zero] using h

/-- Integrated interval bound. The group discrepancies need no sign assumption. -/
theorem weighted_interval {m : ℕ} {s d : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hs : ∀ i ≤ m, 0 ≤ s i)
    (hi : ∀ l r, l ≤ r → r ≤ m+1 → ∑ i ∈ Ico l r, d i ≤ C) :
    (∑ i ∈ range (m+1), s i * d i) ≤ C * (s m + ∑ i ∈ range m, |s (i+1) - s i|) := by
  have ha := fun i (_ : i ∈ range (m+1)) => block_int 0 (s i) (d i)
  have hb := fun i (_ : i ∈ range m) => block_int (s (i+1)) (s i) C
  have h := integral_mono (integrable_finsetSum _ ha)
    ((integrable_finsetSum _ hb).add (block_int 0 (s m) C)) (at_level (s := s) hc hi)
  simp only [Pi.add_apply] at h
  rw [integral_finsetSum _ ha, integral_add (integrable_finsetSum _ hb) (block_int _ _ _),
    integral_finsetSum _ hb] at h
  simp only [block_area, sub_zero, max_eq_left (hs m le_rfl)] at h
  rw [mul_add, mul_comm _ (s m), mul_comm C, sum_mul, add_comm (s m * C)]
  refine le_trans (le_of_eq (sum_congr rfl fun i h => ?_)) (h.trans (add_le_add_left ?_ _))
  · rw [max_eq_left (hs i (by simpa using h))]
  · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ hc
    rw [abs_sub_comm]
    exact max_le (le_abs_self _) (abs_nonneg _)

variable {L t Δ B m : ℕ} {P Q : Finset Pt} {D : SimpleGraph Pt} {i : Pt}

private def bucket (Q : Finset Pt) (f : Pt → ℕ) (j : ℕ) :=
  Q.filter (fun x => f x = j)

private lemma sum_buckets (Q : Finset Pt) (f : Pt → ℕ) (l r : ℕ) (w : Pt → ℝ) :
    (∑ j ∈ Ico l r, ∑ x ∈ bucket Q f j, w x) =
    ∑ x ∈ Q.filter (fun x => f x ∈ Ico l r), w x := by
  have hd : (↑(Ico l r) : Set ℕ).PairwiseDisjoint (bucket Q f) := by
    intro a _ b _ hab
    exact disjoint_left.mpr fun _ hx hy =>
      hab ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  rw [← sum_biUnion hd]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp [bucket, and_left_comm, and_comm]

/-- The anchor estimate supplies the signed interval hypothesis for
arbitrary ordered groups whose consecutive unions retain blockers. -/
theorem grouped_weights (hB : ThmBound L t Δ B) (hb : 0 < B)
    (ha : Admissible L t Δ P D) (hi : i ∈ P) (ho : i ∉ Q)
    (f : Pt → ℕ) (hg : ∀ l r : ℕ, BlockerClosed P (Q.filter (fun x => f x ∈ Ico l r)))
    (s : ℕ → ℝ) (hs : ∀ j ≤ m, 0 ≤ s j) :
    (∑ j ∈ range (m+1), s j * (((Q.filter (fun x => f x = j)).card : ℝ) / B -
        ((Q.filter (fun x => f x = j)).filter (fun x => ¬ Visible P i x)).card)) ≤
      (1 + (Δ:ℝ)) * (s m + ∑ j ∈ range m, |s (j+1) - s j|) := by
  apply weighted_interval (by positivity) hs
  intro l r _ _
  let w := fun x : Pt => 1 / (B:ℝ) - (if ¬ Visible P i x then 1 else 0)
  let U := Q.filter (fun x => f x ∈ Ico l r)
  have e (S : Finset Pt) : (∑ x ∈ S, w x) =
      (S.card : ℝ)/B - (S.filter (fun x => ¬ Visible P i x)).card := by
    simp only [w, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, mul_one_div]
  have he := sum_buckets Q f l r w
  simp only [e, bucket] at he
  rw [he]
  obtain ⟨H,hH,hvis,hc⟩ := anchor hB ha.1 ha.2.1 ha.2.2 hi (hg l r)
    (fun h => ho (mem_filter.mp h).1)
  have hle : H.card ≤ (U.filter (fun x => ¬ Visible P i x)).card :=
    card_le_card fun x hx => mem_filter.mpr ⟨hH hx, hvis x hx⟩
  have h₁ : U.card % B < B := Nat.mod_lt _ hb
  have h₂ := Nat.div_add_mod U.card B
  have h₃ : B * (U.card / B) ≤ B * (H.card + Δ) := Nat.mul_le_mul_left B hc
  have h₄ : (U.card : ℝ) ≤ B * ((H.card:ℝ) + Δ + 1) := by
    exact_mod_cast (show U.card ≤ B * (H.card + Δ + 1) by rw [Nat.mul_add, Nat.mul_one]; omega)
  have h₅ := (div_le_iff₀ (by positivity : 0 < (B:ℝ))).mpr
    (h₄.trans_eq (mul_comm _ _))
  dsimp [U] at h₅ hle
  linarith [(Nat.cast_le (α := ℝ)).mpr hle]

/-- Slope of the line through an anchor with a chosen horizontal coordinate. -/
def angle (X : Pt → ℝ) (i x : Pt) : ℝ := (x.2 - i.2) / (X x - X i)

private lemma between {a b u v w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (eq : (a+b)*w = a*u + b*v) : min u v ≤ w ∧ w ≤ max u v := by
  constructor
  · apply le_of_mul_le_mul_left _ (add_pos ha hb)
    rw [eq, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le)
  · apply le_of_mul_le_mul_left _ (add_pos ha hb)
    rw [eq, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)

/-- Consecutive groups in slope order preserve all blockers. Q can be
any convex restriction to the right, in particular any interval of ranks
or of abscissas. A group number can count the preceding distinct slopes. -/
theorem slope_blocks (hQ : BlockerClosed P Q)
    (X : Pt → ℝ) (hx : ∀ a b : ℝ, ∀ x y : Pt, X (a • x + b • y) = a*X x + b*X y)
    (hr : ∀ x ∈ Q, X i < X x) (index : ℝ → ℕ) (hm : Monotone index)
    (l r : ℕ) : BlockerClosed P (Q.filter (fun x => index (angle X i x) ∈ Ico l r)) := by
  refine ⟨(filter_subset _ _).trans hQ.1, ?_⟩
  intro x he y hf z hz hseg
  obtain ⟨ex,bx⟩ := mem_filter.mp he
  obtain ⟨ey,by'⟩ := mem_filter.mp hf
  have ez := hQ.2 x ex y ey z hz hseg
  obtain ⟨u,hu,hu',e⟩ := mem_openSegment_iff'.mp hseg
  have heq (p : Pt) (hp : p ∈ Q) :
      (X p-X i)*angle X i p = p.2-i.2 := mul_div_cancel₀ _ (sub_ne_zero.mpr (hr p hp).ne')
  have he' : ((1-u)*(X x-X i)+u*(X y-X i))*angle X i z =
      (1-u)*(X x-X i)*angle X i x + u*(X y-X i)*angle X i y := by
    rw [show (1-u)*(X x-X i)+u*(X y-X i) = X z-X i by rw [e,hx]; ring,
      heq z ez, mul_assoc, heq x ex, mul_assoc, heq y ey, e]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  have hb := between (mul_pos (sub_pos.mpr hu') (sub_pos.mpr (hr _ ex)))
    (mul_pos hu (sub_pos.mpr (hr _ ey))) he'
  have h₁ := hm hb.1
  have h₂ := hm hb.2
  rw [hm.map_min] at h₁
  rw [hm.map_max] at h₂
  rw [mem_Ico] at bx by'
  exact mem_filter.mpr ⟨ez, mem_Ico.mpr ⟨(le_min bx.1 by'.1).trans h₁,
    h₂.trans_lt (max_lt bx.2 by'.2)⟩⟩

/-- Equation (5.5) with the actual blocked counts and arbitrary nonnegative weights. -/
theorem eq_5_5 (hB : ThmBound L t Δ B) (hb : 0 < B)
    (ha : Admissible L t Δ P D) (hi : i ∈ P) (hQ : BlockerClosed P Q)
    (X : Pt → ℝ) (hx : ∀ a b : ℝ, ∀ x y : Pt, X (a • x + b • y) = a*X x + b*X y)
    (hr : ∀ x ∈ Q, X i < X x) (index : ℝ → ℕ) (hm : Monotone index)
    (s : ℕ → ℝ) (hs : ∀ j ≤ m, 0 ≤ s j) :
    let G := fun j => Q.filter (fun x => index (angle X i x) = j)
    (∑ j ∈ range (m+1), s j * (((G j).card : ℝ) / B -
        ((G j).filter (fun x => ¬ Visible P i x)).card)) ≤
      (1 + (Δ:ℝ)) * (s m + ∑ j ∈ range m, |s (j+1) - s j|) :=
  grouped_weights hB hb ha hi (fun h => (hr i h).false) (fun x => index (angle X i x))
    (slope_blocks hQ X hx hr index hm) s hs

/-- Strict prefix membership at slope a. -/
private def below (X : Pt → ℝ) (i x : Pt) (a : ℝ) : ℝ :=
  if x.2-i.2 < a*(X x-X i) then 1 else 0

private lemma movement (X : Pt → ℝ) (i x : Pt) (a : ℕ → ℝ) (m : ℕ)
    (ha : ∀ j < m, a j ≤ a (j+1)) :
    ∑ j ∈ range m, |below X i x (a (j+1)) - below X i x (a j)| ≤ 1 := by
  by_cases h : X i ≤ X x
  · have e (j) (hj : j ∈ range m) : below X i x (a j) ≤ below X i x (a (j+1)) := by
      have hm := mul_le_mul_of_nonneg_right (ha j (mem_range.mp hj)) (sub_nonneg.mpr h)
      unfold below
      split_ifs <;> linarith
    rw [sum_congr rfl (fun j hj => abs_of_nonneg (sub_nonneg.mpr (e j hj))),
        sum_range_sub (fun j => below X i x (a j))]
    unfold below
    split_ifs <;> norm_num
  · have e (j) (hj : j ∈ range m) : below X i x (a (j+1)) ≤ below X i x (a j) := by
      have hm := mul_le_mul_of_nonpos_right (ha j (mem_range.mp hj)) (sub_nonpos.mpr (le_of_not_ge h))
      unfold below
      split_ifs <;> linarith
    rw [sum_congr rfl (fun j hj => (abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.mpr (e j hj)))),
        sum_range_sub' (fun j => below X i x (a j))]
    unfold below
    split_ifs <;> norm_num

/-- Prefix point in the tiling for a general choice of steps. -/
def mark {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Finset Pt) (X : Pt → ℝ) (i : Pt) (step : Pt → E) (a : ℝ) : E :=
  ∑ x ∈ P, below X i x a • step x

/-- Equation (5.6). Each label's strict-prefix membership changes at most
once, so even the sharper bound √2 holds. -/
theorem eq_5_6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Finset Pt) (X : Pt → ℝ) (i : Pt) (step : Pt → E)
    (hs : ∀ x ∈ P, ‖step x‖ ≤ Real.sqrt 2 / P.card)
    (a : ℕ → ℝ) (m : ℕ) (ha : ∀ j < m, a j ≤ a (j+1)) :
    (∑ j ∈ range m, ‖mark P X i step (a (j+1)) - mark P X i step (a j)‖) ≤ Real.sqrt 2 := by
  rcases P.eq_empty_or_nonempty with rfl|hne
  · simp [mark]
  have hn : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  simp only [mark, ← sum_sub_distrib, ← sub_smul]
  refine (sum_le_sum (fun j _ => norm_sum_le P _)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => Real.sqrt 2 / P.card) ?_).trans ?_
  · intro x hx
    simp only [norm_smul, Real.norm_eq_abs, ← sum_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (movement X i x a m ha)).trans (hs x hx)
  · rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']

end BLBC.Submission
