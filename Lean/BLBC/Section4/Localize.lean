import BLBC.Section4.Measures
import BLBC.Anchor

/-!
# Localization around an anchor (Lemma 4.1)

Count a point to the right once it is below the moving line, and a point
to the left until it is below the line. The resulting progress variable is
monotone and its increments control displacement of the mark in both
coordinates. Quantizing it and partner rank gives at most (m+1)² cells
per anchor for any n. Tied events need no special handling.
-/
namespace BLBC.Sweep
open Classical Finset
noncomputable section

variable {P : Finset Pt} {i j k : Pt} {a b : ℝ} {m : ℕ}

def under (P : Finset Pt) (i : Pt) (a : ℝ) (k : Pt) : ℝ :=
  if intercept P a k < intercept P a i then 1 else 0

def passed (P : Finset Pt) (i : Pt) (a : ℝ) (k : Pt) : ℝ :=
  if X P i ≤ X P k then under P i a k else 1 - under P i a k

def progress (P : Finset Pt) (i : Pt) (a : ℝ) :=
  (∑ k ∈ P, passed P i a k) / P.card

lemma change_under (P : Finset Pt) (i k : Pt) (hab : a ≤ b) :
    |under P i b k - under P i a k| = passed P i b k - passed P i a k := by
  by_cases hx : X P i ≤ X P k
  · have h : intercept P a k < intercept P a i → intercept P b k < intercept P b i := by
      unfold intercept
      intro e
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hx)]
    simp only [passed,ite_eq_left hx]
    apply abs_of_nonneg
    unfold under
    split_ifs <;> norm_num
    grind
  · have h : intercept P b k < intercept P b i → intercept P a k < intercept P a i := by
      unfold intercept
      intro e
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (le_of_not_ge hx))]
    simp only [passed,ite_eq_right hx,under]
    split_ifs <;> norm_num
    grind

lemma progress_mono (P : Finset Pt) (i : Pt) : Monotone (progress P i) := by
  intro a b hab
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun k _ => sub_nonneg.mp ?_
  rw [← change_under P i k hab]
  exact abs_nonneg _

lemma progress_bounds (P : Finset Pt) (i : Pt) (a : ℝ) :
    0 ≤ progress P i a ∧ progress P i a ≤ 1 := by
  by_cases hn : P.card = 0
  · simp [progress,hn]
  have h : Box P (passed P i a) := by
    intro k _
    unfold passed under
    split_ifs <;> norm_num
  obtain ⟨h₁,h₂⟩ := mass_bounds h
  exact ⟨div_nonneg h₁ (Nat.cast_nonneg _),(div_le_one (by positivity : 0 < (P.card:ℝ))).mpr h₂⟩

lemma base_under (P : Finset Pt) (i j : Pt) :
    base P i j = massPoint P (under P i (slope P i j)) := by
  have h : ∀ k ∈ P, (if k ∈ below P i j then (1:ℝ) else 0) =
      under P i (slope P i j) k := by intro k hk; simp [below,under,hk]
  exact Prod.ext (congrArg (· / (P.card:ℝ)) (sum_congr rfl h))
    (congrArg (· / (P.card:ℝ)) (sum_congr rfl fun k hk => congrArg (· * R P k) (h k hk)))

lemma under_bound (P : Finset Pt) (i : Pt) (hab : a ≤ b)
    (f : Pt → ℝ) (hf : ∀ k ∈ P, |f k| ≤ 1) :
    |(∑ k ∈ P, under P i b k * f k) / P.card -
      (∑ k ∈ P, under P i a k * f k) / P.card| ≤ progress P i b - progress P i a := by
  unfold progress
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card),← sub_div,← sum_sub_distrib,
    ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [← sub_mul,abs_mul,← change_under P i k hab]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf k hk)

lemma base_dist_le (h : slope P i j ≤ slope P i k) :
    dist (base P i k) (base P i j) ≤ progress P i (slope P i k) - progress P i (slope P i j) := by
  rw [base_under,base_under,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  refine ⟨?_,under_bound P i h (R P) (fun l hl => by rw [abs_of_pos (R_pos hl)]; exact R_le hl)⟩
  simpa only [massPoint,mul_one] using under_bound P i h (fun _ => 1) (by simp)

def bin (m : ℕ) (v : ℝ) := ⌊(m:ℝ) * v⌋₊

lemma bin_mono (m : ℕ) : Monotone (bin m) := fun _ _ h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

lemma bin_le (m : ℕ) (h : a ≤ 1) : bin m a ≤ m := by
  simpa [bin] using bin_mono m h

lemma bin_close (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : bin m a = bin m b) :
    |a-b| < 1 / (m:ℝ) := by
  have hx : (bin m a : ℝ) ≤ m * a := Nat.floor_le (by positivity)
  have hy : (bin m b : ℝ) ≤ m * b := Nat.floor_le (by positivity)
  have hx' : (m:ℝ) * a < bin m a + 1 := Nat.lt_floor_add_one _
  have hy' : (m:ℝ) * b < bin m b + 1 := Nat.lt_floor_add_one _
  rw [he] at hx hx'
  rw [abs_lt]
  constructor
  · rw [neg_lt,lt_div_iff₀ (by positivity : (0:ℝ) < m)]; linarith
  · rw [lt_div_iff₀ (by positivity : (0:ℝ) < m)]; linarith

def cell (P : Finset Pt) (m : ℕ) (i j : Pt) :=
  (bin m (progress P i (slope P i j)), bin m (R P j))

lemma cell_dist (hm : 0 < m) (hj : j ∈ P) (hk : k ∈ P) (e : cell P m i j = cell P m i k) :
    dist (pairMark P (i,j)) (pairMark P (i,k)) < 1 / (m:ℝ) := by
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  have hb := bin_close hm (progress_bounds P i (slope P i j)).1
    (progress_bounds P i (slope P i k)).1 e₁
  have hr := bin_close hm (R_pos hj).le (R_pos hk).le e₂
  unfold pairMark
  rw [Prod.dist_eq,max_lt_iff,Prod.dist_eq (x := (R P i,R P j)),max_lt_iff]
  dsimp only
  rw [dist_self]
  refine ⟨?_,by positivity,by rwa [Real.dist_eq]⟩
  rcases le_total (slope P i k) (slope P i j) with h|h
  · exact (base_dist_le h).trans_lt (lt_of_le_of_lt (le_abs_self _) hb)
  · rw [dist_comm]
    rw [abs_sub_comm] at hb
    exact (base_dist_le h).trans_lt (lt_of_le_of_lt (le_abs_self _) hb)


def partners (P : Finset Pt) (i : Pt) := P.filter fun j => X P i < X P j
def groupAt (P : Finset Pt) (m : ℕ) (i : Pt) (r : ℕ × ℕ) :=
  (partners P i).filter fun j => cell P m i j = r

private lemma mix_min_max {u v x y z : ℝ} (hu : 0 < u) (hv : 0 < v)
    (he : (u + v) * z = u*x + v*y) :
    min x y ≤ z ∧ z ≤ max x y := by
  constructor
  · apply le_of_mul_le_mul_left _ (add_pos hu hv)
    rw [he,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu.le)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hv.le)
  · apply le_of_mul_le_mul_left _ (add_pos hu hv)
    rw [he,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu.le)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hv.le)

private lemma mono_mid {x y z : ℝ} {f : ℝ → ℕ} (hf : Monotone f)
    (h : min x y ≤ z ∧ z ≤ max x y) (he : f x = f y) : f z = f x := by
  have hl := hf h.1
  have hr := hf h.2
  rw [hf.map_min,he,min_self] at hl
  rw [hf.map_max,he,max_self] at hr
  exact (le_antisymm hr hl).trans he.symm

lemma rank_mono_X (hj : j ∈ P) (hk : k ∈ P) (h : X P j ≤ X P k) : R P j ≤ R P k := by
  rcases h.lt_or_eq with h|h
  · exact (R_strict hj h).le
  · exact (congrArg (R P) (X_inj hj hk h)).le

lemma group_closed (P : Finset Pt) (m : ℕ) (i : Pt) (r : ℕ × ℕ) :
    BlockerClosed P (groupAt P m i r) := by
  refine ⟨(filter_subset _ _).trans (filter_subset _ _),?_⟩
  intro j hj k hk l hl hseg
  obtain ⟨hj,ej⟩ := mem_filter.mp hj
  obtain ⟨hk,ek⟩ := mem_filter.mp hk
  obtain ⟨hj,hx⟩ := mem_filter.mp hj
  obtain ⟨hk,hy⟩ := mem_filter.mp hk
  obtain ⟨t,ht,ht',hpos⟩ := mem_openSegment_iff'.mp hseg
  have hmix : (1-t+t)*X P l = (1-t)*X P j + t*X P k := by
    rw [hpos,X_mix]; ring
  have hxb := mix_min_max (sub_pos.mpr ht') ht hmix
  have hx' := (lt_min hx hy).trans_le hxb.1
  have hr : min (R P j) (R P k) ≤ R P l ∧ R P l ≤ max (R P j) (R P k) := by
    rcases le_total (X P j) (X P k) with h|h
    · rw [min_eq_left h,max_eq_right h] at hxb
      exact ⟨(min_le_left _ _).trans (rank_mono_X hj hl hxb.1),
        (rank_mono_X hl hk hxb.2).trans (le_max_right _ _)⟩
    · rw [min_eq_right h,max_eq_left h] at hxb
      exact ⟨(min_le_right _ _).trans (rank_mono_X hk hl hxb.1),
        (rank_mono_X hl hj hxb.2).trans (le_max_left _ _)⟩
  have hs (p : Pt) (h : X P i < X P p) : (X P p - X P i)*slope P i p = p.2-i.2 :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')
  have hs' : ((1-t)*(X P j-X P i) + t*(X P k-X P i))*slope P i l =
      (1-t)*(X P j-X P i)*slope P i j + t*(X P k-X P i)*slope P i k := by
    rw [show (1-t)*(X P j-X P i) + t*(X P k-X P i) = X P l-X P i by
      rw [hpos,X_mix];ring,hs l hx',mul_assoc,hs j hx,mul_assoc,hs k hy,hpos]
    simp only [Prod.snd_add, Prod.smul_snd,smul_eq_mul]
    ring
  have hsb := mix_min_max (mul_pos (sub_pos.mpr ht') (sub_pos.mpr hx))
    (mul_pos ht (sub_pos.mpr hy)) hs'
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj (ej.trans ek.symm)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hx'⟩,
    (Prod.ext (mono_mid ((bin_mono m).comp (progress_mono P i)) hsb e₁)
      (mono_mid (bin_mono m) hr e₂)).trans ej⟩

end
end BLBC.Sweep
