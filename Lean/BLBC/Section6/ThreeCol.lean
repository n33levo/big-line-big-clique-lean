import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# §6, "Three columns": the ordinal comparison lemma (eq. `ordinal`)

The manuscript's claim: suppose normalized values `P_j(u,v)`, `R_j(u,v)` (`u v ∈ ℚ`) satisfy

* `P_j(0,0) = R_j(0,0) = 0` and `P_j(1,1) + R_j(1,1) = 1`;
* for any two fixed rational pairs, eventually `P_j` respects strict order of `u`, `R_j` respects
  strict order of `v`, and `P_j + R_j` respects strict order of `u + v`.

Then `P_j(u,v) → u/2` and `R_j(u,v) → v/2`.

The manuscript argues by compactness: diagonal extraction, monotone extension, and a Cauchy
equation for the limits. We give a direct quantitative proof instead.

* On the finite grid `(a/(nK), b/(nK))`, `|a|,|b| ≤ M`, all comparisons hold simultaneously
  for large `j`.
* On such a grid, a purely finite argument (`det_bound`) shows that
  `|P(αK/(nK), ·) − α/(2n)| ≤ (7L+1)/J`, where `K = 20J+1`.

This proves the same statement with no extra hypotheses.
-/

namespace BLBC.ThreeCol

open Filter Topology

/-- Comparison hypotheses on the integer grid `[-M,M]²`. -/
structure Cmp (f g : ℤ → ℤ → ℝ) (M : ℤ) : Prop where
  hf : ∀ a b a' b', -M ≤ a → a ≤ M → -M ≤ b → b ≤ M → -M ≤ a' → a' ≤ M → -M ≤ b' → b' ≤ M →
    a < a' → f a b < f a' b'
  hg : ∀ a b a' b', -M ≤ a → a ≤ M → -M ≤ b → b ≤ M → -M ≤ a' → a' ≤ M → -M ≤ b' → b' ≤ M →
    b < b' → g a b < g a' b'
  hs : ∀ a b a' b', -M ≤ a → a ≤ M → -M ≤ b → b ≤ M → -M ≤ a' → a' ≤ M → -M ≤ b' → b' ≤ M →
    a + b < a' + b' → f a b + g a b < f a' b' + g a' b'

/-- Normalization at `(0,0)` and `(N,N)`. -/
structure Norm (f g : ℤ → ℤ → ℝ) (N : ℤ) : Prop where
  f00 : f 0 0 = 0
  g00 : g 0 0 = 0
  one : f N N + g N N = 1

variable {f g : ℤ → ℤ → ℝ} {M N : ℤ}

lemma Cmp.swap (h : Cmp f g M) : Cmp (fun a b => g b a) (fun a b => f b a) M where
  hf a b a' b' h1 h2 h3 h4 h5 h6 h7 h8 hlt := h.hg b a b' a' h3 h4 h1 h2 h7 h8 h5 h6 hlt
  hg a b a' b' h1 h2 h3 h4 h5 h6 h7 h8 hlt := h.hf b a b' a' h3 h4 h1 h2 h7 h8 h5 h6 hlt
  hs a b a' b' h1 h2 h3 h4 h5 h6 h7 h8 hlt := by
    have := h.hs b a b' a' h3 h4 h1 h2 h7 h8 h5 h6 (by linarith)
    linarith

lemma Norm.swap (h : Norm f g N) : Norm (fun a b => g b a) (fun a b => f b a) N where
  f00 := h.g00
  g00 := h.f00
  one := by have := h.one; linarith

lemma Cmp.p_le (h : Cmp f g M) {a a' : ℤ} (h1 : -M ≤ a) (h2 : a ≤ a') (h3 : a' ≤ M) :
    f a 0 ≤ f a' 0 := by
  rcases h2.lt_or_eq with h2 | rfl
  · exact (h.hf a 0 a' 0 h1 (by omega) (by omega) (by omega) (by omega) h3 (by omega)
      (by omega) h2).le
  · exact le_rfl

/-- Key comparison: a `p`-increment over `m` steps is less than an `r`-increment over `m+5`. -/
lemma Cmp.key (h : Cmp f g M) (a b m : ℤ) (h0 : 0 ≤ m) (h1 : -M + 1 ≤ a) (h2 : a + m + 1 ≤ M)
    (h3 : -M ≤ b) (h4 : b + m + 5 ≤ M) :
    f (a + m) 0 - f a 0 < g 0 (b + m + 5) - g 0 b := by
  have e1 := h.hf (a + m) 0 (a + m + 1) (b + 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have e2 := h.hg 0 b (a + m + 1) (b + 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have e3 := h.hs (a + m + 1) (b + 1) (a - 1) (b + m + 4) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e4 := h.hf (a - 1) (b + m + 4) a 0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have e5 := h.hg (a - 1) (b + m + 4) 0 (b + m + 5) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  linarith

/-- The symmetric comparison (an `r`-increment below a `p`-increment). -/
lemma Cmp.key' (h : Cmp f g M) (a b m : ℤ) (h0 : 0 ≤ m) (h1 : -M + 1 ≤ b) (h2 : b + m + 1 ≤ M)
    (h3 : -M ≤ a) (h4 : a + m + 5 ≤ M) :
    g 0 (b + m) - g 0 b < f (a + m + 5) 0 - f a 0 :=
  h.swap.key b a m h0 h1 h2 h3 h4

/-- Telescoping: `J` consecutive increments, each above `x`. -/
lemma telescope (φ : ℤ → ℝ) (s w : ℤ) (x : ℝ) :
    ∀ J : ℕ, (∀ i : ℕ, i < J → x ≤ φ (s + (i + 1) * w) - φ (s + i * w)) →
      J * x ≤ φ (s + J * w) - φ s
  | 0, _ => by simp
  | J + 1, hJ => by
    have ih := telescope φ s w x J (fun i hi => hJ i (by omega))
    have := hJ J (by omega)
    push_cast at this ⊢
    linarith

/-- Chaining blocks of length `w`, each within `η` of `B`. -/
lemma chain (φ : ℤ → ℝ) (s w : ℤ) (B η : ℝ) :
    ∀ k : ℕ, (∀ i : ℕ, i < k → |φ (s + (i + 1) * w) - φ (s + i * w) - B| ≤ η) →
      |φ (s + k * w) - φ s - k * B| ≤ k * η
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := chain φ s w B η k (fun i hi => hk i (by omega))
    have := hk k (by omega)
    push_cast at this ⊢
    have e : φ (s + (k + 1) * w) - φ s - (k + 1) * B =
        (φ (s + k * w) - φ s - k * B) + (φ (s + (k + 1) * w) - φ (s + k * w) - B) := by ring
    rw [e]
    calc _ ≤ |φ (s + k * w) - φ s - k * B| + |φ (s + (k + 1) * w) - φ (s + k * w) - B| :=
          abs_add_le _ _
      _ ≤ k * η + η := add_le_add ih this
      _ = (k + 1) * η := by ring

/-! ### The finite estimate -/

section Det

variable (hC : Cmp f g M) (hN : Norm f g N)
include hC hN

/-- `p(N-1) < 1`. -/
lemma p_lt_one (hN1 : 1 ≤ N) (hNM : N + 1 ≤ M) : f (N - 1) 0 < 1 := by
  have e1 := hC.hf (N - 1) 0 N N (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have e2 := hC.hg 0 (N - 1) N N (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have e3 : g 0 0 ≤ g 0 (N - 1) := by
    rcases (show (0 : ℤ) ≤ N - 1 by omega).lt_or_eq with h | h
    · exact (hC.hg 0 0 0 (N - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) h).le
    · rw [← h]
  have := hN.one
  have := hN.g00
  linarith

/-- Small windows: a `p`-increment over `10` steps is below `1/J`. -/
lemma small_win (J : ℕ) (hJ : 1 ≤ J) (hJN : 20 * (J : ℤ) + 1 ≤ N) (hNM : N + 40 ≤ M)
    (a : ℤ) (ha : -M + 1 ≤ a) (ha' : a + 11 ≤ M) :
    f (a + 10) 0 - f a 0 < 1 / J := by
  have hpos : (0 : ℝ) < J := by exact_mod_cast hJ
  set x := f (a + 10) 0 - f a 0 with hx
  have hwin : ∀ i : ℕ, i < J → x ≤ f (0 + (i + 1) * 20) 0 - f (0 + i * 20) 0 := by
    intro i hi
    have hi' : (i : ℤ) + 1 ≤ J := by exact_mod_cast hi
    have k1 := hC.key a 0 10 (by norm_num) ha (by omega) (by omega) (by omega)
    have k2 := hC.key' (0 + i * 20) 0 15 (by norm_num) (by omega) (by omega) (by omega)
      (by omega)
    have e : (0 : ℤ) + (i + 1) * 20 = 0 + i * 20 + 15 + 5 := by ring
    rw [e]
    simp only [zero_add] at k1 k2 ⊢
    have e' : (10 : ℤ) + 5 = 15 := by norm_num
    rw [e'] at k1
    linarith
  have tel := telescope (fun t => f t 0) 0 20 x J hwin
  simp only [zero_add] at tel
  have hle : f (J * 20) 0 ≤ f (N - 1) 0 := hC.p_le (by omega) (by omega) (by omega)
  have h1 := p_lt_one hC hN (by omega) (by omega)
  have hf0 := hN.f00
  rw [lt_div_iff₀ hpos]
  linarith

end Det

/-- The deterministic estimate on a grid: with `K = 20J+1`, `N = nK`, `M = (L+1)K + 40`,
`|f (αK) b − α/(2n)| ≤ (7L+1)/J` for `|α| ≤ L` and `|b| ≤ M - 1`. -/
theorem det_bound (n K J L : ℕ) (hn : 1 ≤ n) (hnL : n ≤ L) (hK : K = 20 * J + 1) (hJ : 1 ≤ J)
    (hC : Cmp f g ((L + 1) * K + 40)) (hN : Norm f g (n * K))
    (α : ℤ) (hα1 : -(L : ℤ) ≤ α) (hα2 : α ≤ L) (b : ℤ) (hb1 : -((L + 1) * K + 40 : ℤ) + 1 ≤ b)
    (hb2 : b + 1 ≤ (L + 1) * K + 40) :
    |f (α * K) b - α / (2 * n)| ≤ (7 * L + 1) / J := by
  set M : ℤ := (L + 1) * K + 40 with hM
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  set η : ℝ := 1 / J with hη
  have hηpos : 0 < η := by positivity
  have hK1 : (1 : ℤ) ≤ K := by omega
  have hKJ : (K : ℤ) = 20 * J + 1 := by exact_mod_cast hK
  have hK0 : (0 : ℤ) ≤ K := by omega
  have hnK : (K : ℤ) ≤ n * K := by
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have := Int.mul_le_mul_of_nonneg_right this hK0
    linarith
  have hnLK : (n : ℤ) * K ≤ L * K :=
    Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hnL) hK0
  have hLK : (0 : ℤ) ≤ L * K := by positivity
  have hαK1 : -((L : ℤ) * K) ≤ α * K := by
    have := Int.mul_le_mul_of_nonneg_right hα1 hK0
    linarith
  have hαK2 : α * K ≤ (L : ℤ) * K := Int.mul_le_mul_of_nonneg_right hα2 hK0
  have hMexp : M = L * K + K + 40 := by rw [hM]; ring
  set N : ℤ := n * K with hNdef
  have hJN : 20 * (J : ℤ) + 1 ≤ N := by omega
  have hNM : N + 40 ≤ M := by omega
  -- small windows for `p` and for `r`
  have swp := fun a (h1 : -M + 1 ≤ a) (h2 : a + 11 ≤ M) =>
    small_win hC hN J hJ (by exact_mod_cast hJN) hNM a h1 h2
  have swr := fun a (h1 : -M + 1 ≤ a) (h2 : a + 11 ≤ M) =>
    small_win hC.swap hN.swap J hJ (by exact_mod_cast hJN) hNM a h1 h2
  have pmono := fun {a a'} (h1 : -M ≤ a) (h2 : a ≤ a') (h3 : a' ≤ M) => hC.p_le h1 h2 h3
  have rmono := fun {a a'} (h1 : -M ≤ a) (h2 : a ≤ a') (h3 : a' ≤ M) => hC.swap.p_le h1 h2 h3
  -- the block value
  set B : ℝ := f K 0 with hB
  have hf00 := hN.f00
  have hg00 := hN.g00
  have block : ∀ t : ℤ, -M + 1 ≤ t → t + K + 11 ≤ M → |f (t + K) 0 - f t 0 - B| ≤ η := by
    intro t h1 h2
    have k1 := hC.key t 0 K (by omega) h1 (by omega) (by omega) (by omega)
    have k2 := hC.key' 0 0 (K + 5) (by omega) (by omega) (by omega) (by omega) (by omega)
    have k3 := hC.key 0 0 K (by omega) (by omega) (by omega) (by omega) (by omega)
    have k4 := hC.key' t 0 (K + 5) (by omega) (by omega) (by omega) (by omega) (by omega)
    have s1 := swp K (by omega) (by omega)
    have s2 := swp (t + K) (by omega) (by omega)
    simp only [zero_add] at k1 k2 k3 k4
    have e1 : (0 : ℤ) + 0 = 0 := rfl
    have e2 : t + (K + 5) + 5 = t + K + 10 := by ring
    have e3 : (K : ℤ) + 5 + 5 = K + 10 := by ring
    rw [e2] at k4
    rw [e3] at k2
    rw [abs_le]
    constructor <;> linarith
  -- chain from the base point `-L K`
  have chainAt : ∀ k : ℕ, (k : ℤ) ≤ 2 * L →
      |f (-(L * K) + k * K) 0 - f (-(L * K)) 0 - k * B| ≤ k * η := by
    intro k hk
    apply chain (fun t => f t 0) (-(L * K)) K B η k
    intro i hi
    have hi' : (i : ℤ) + 1 ≤ 2 * L := by
      have : (i : ℤ) < k := by exact_mod_cast hi
      omega
    have hiK : ((i : ℤ) + 1) * K ≤ 2 * L * K := Int.mul_le_mul_of_nonneg_right hi' hK0
    have hiK0 : (0 : ℤ) ≤ i * K := by positivity
    have e : -(L * K : ℤ) + (i + 1) * K = -(L * K) + i * K + K := by ring
    rw [e]
    exact block _ (by linarith) (by linarith)
  -- values at `0` and at `α K`
  have hL0 : (0 : ℤ) ≤ L := by positivity
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, (k0 : ℤ) = L := ⟨L, rfl⟩
  obtain ⟨kα, hkα⟩ : ∃ kα : ℕ, (kα : ℤ) = α + L := ⟨(α + L).toNat, Int.toNat_of_nonneg (by omega)⟩
  have c0 := chainAt k0 (by omega)
  have cα := chainAt kα (by omega)
  have e0 : -(L * K : ℤ) + k0 * K = 0 := by rw [hk0]; ring
  have eα : -(L * K : ℤ) + kα * K = α * K := by rw [hkα]; ring
  rw [e0, hf00] at c0
  rw [eα] at cα
  have hk0R : (k0 : ℝ) = L := by exact_mod_cast hk0
  have hkαR : (kα : ℝ) = α + L := by exact_mod_cast hkα
  rw [hk0R] at c0
  rw [hkαR] at cα
  -- `|f(αK) − αB| ≤ (α + 2L) η ≤ 3 L η`
  have hαR1 : -(L : ℝ) ≤ α := by exact_mod_cast hα1
  have hαR2 : (α : ℝ) ≤ L := by exact_mod_cast hα2
  have hαη : (α : ℝ) * η ≤ L * η := mul_le_mul_of_nonneg_right hαR2 hηpos.le
  have hLη : (0 : ℝ) ≤ L * η := by positivity
  have hpα : |f (α * K) 0 - α * B| ≤ 3 * L * η := by
    rw [abs_le] at c0 cα ⊢
    obtain ⟨c01, c02⟩ := c0
    obtain ⟨cα1, cα2⟩ := cα
    constructor
    · nlinarith
    · nlinarith
  -- the value at `N = nK` is close to `1/2`
  have chN : |f (0 + n * K) 0 - f 0 0 - n * B| ≤ n * η := by
    apply chain (fun t => f t 0) 0 K B η n
    intro i hi
    have hi' : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
    have hiK : ((i : ℤ) + 1) * K ≤ n * K := Int.mul_le_mul_of_nonneg_right hi' hK0
    have hiK0 : (0 : ℤ) ≤ i * K := by positivity
    have e : (0 : ℤ) + (i + 1) * K = 0 + i * K + K := by ring
    rw [e]
    exact block _ (by linarith) (by linarith)
  simp only [zero_add] at chN
  rw [hf00, sub_zero] at chN
  have pN : |f N 0 - 1 / 2| ≤ 2 * η := by
    have a1 := hC.key 0 0 N (by omega) (by omega) (by omega) (by omega) (by omega)
    have a2 := hC.key' 0 0 N (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [zero_add] at a1 a2
    have r1 := swr N (by omega) (by omega)
    have r2 := rmono (a := N + 5) (a' := N + 10) (by omega) (by omega) (by omega)
    have q1 := swp N (by omega) (by omega)
    have q2 := pmono (a := N + 5) (a' := N + 10) (by omega) (by omega) (by omega)
    have m1 := swp (N - 1) (by omega) (by omega)
    have m2 := pmono (a := N) (a' := N - 1 + 10) (by omega) (by omega) (by omega)
    have m3 := swr (N - 1) (by omega) (by omega)
    have m4 := rmono (a := N) (a' := N - 1 + 10) (by omega) (by omega) (by omega)
    have m5 := pmono (a := N + 1) (a' := N + 10) (by omega) (by omega) (by omega)
    have m6 := rmono (a := N + 1) (a' := N + 10) (by omega) (by omega) (by omega)
    have u1 := hC.hf (N - 1) 0 N N (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have u2 := hC.hg 0 (N - 1) N N (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have u3 := hC.hf N N (N + 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have u4 := hC.hg N N 0 (N + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have one := hN.one
    rw [hf00] at a1 a2
    rw [hg00] at a1 a2
    have e1 : N - 1 + 10 = N + 9 := by ring
    rw [e1] at m1 m2 m3 m4
    have e2 : N + 0 + 5 = N + 5 := by ring
    rw [abs_le]
    constructor <;> linarith
  -- hence `B` is close to `1/(2n)`
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hBn : |α * B - α / (2 * n)| ≤ 3 * L * η := by
    have h1 : |n * B - 1 / 2| ≤ (n + 2) * η := by
      have : n * B - 1 / 2 = (f N 0 - 1 / 2) - (f N 0 - n * B) := by ring
      rw [this]
      calc _ ≤ |f N 0 - 1 / 2| + |f N 0 - n * B| := abs_sub _ _
        _ ≤ 2 * η + n * η := add_le_add pN chN
        _ = (n + 2) * η := by ring
    have h2 : α * B - α / (2 * n) = (α / n) * (n * B - 1 / 2) := by
      field_simp
    rw [h2, abs_mul]
    have h3 : |(α : ℝ) / n| ≤ L / n := by
      rw [abs_div, abs_of_pos hnpos]
      gcongr
      exact abs_le.2 ⟨hαR1, hαR2⟩
    have h4 : (L : ℝ) / n * ((n + 2) * η) ≤ 3 * L * η := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hnpos]
      have hL : (0 : ℝ) ≤ L := by positivity
      have := mul_le_mul_of_nonneg_left (show (n : ℝ) + 2 ≤ 3 * n by linarith)
        (mul_nonneg hL hηpos.le)
      nlinarith
    calc _ ≤ (L : ℝ) / n * ((n + 2) * η) :=
          mul_le_mul h3 h1 (abs_nonneg _) (by positivity)
      _ ≤ _ := h4
  -- the envelope around `f (αK) b`
  have v1 := hC.hf (α * K - 1) 0 (α * K) b (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have v2 := hC.hf (α * K) b (α * K + 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have w1 := swp (α * K - 1) (by omega) (by omega)
  have w2 := pmono (a := α * K) (a' := α * K - 1 + 10) (by omega) (by omega) (by omega)
  have w3 := swp (α * K) (by omega) (by omega)
  have w4 := pmono (a := α * K + 1) (a' := α * K + 10) (by omega) (by omega) (by omega)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (le_trans hn hnL)
  have hfin : (7 * L + 1 : ℝ) / J = (7 * L + 1) * η := by rw [hη]; ring
  rw [hfin, abs_le]
  rw [abs_le] at hpα hBn
  obtain ⟨p1, p2⟩ := hpα
  obtain ⟨q1, q2⟩ := hBn
  have hfη : (7 * L + 1 : ℝ) * η = 7 * (L * η) + η := by ring
  rw [hfη]
  constructor <;> linarith

/-! ### The limit statement -/

lemma ev_imp {p : Prop} {Q : ℕ → Prop} (h : p → ∀ᶠ j in atTop, Q j) :
    ∀ᶠ j in atTop, p → Q j := by
  by_cases hp : p
  · exact (h hp).mono fun j hj _ => hj
  · exact Eventually.of_forall fun j h => absurd h hp

/-- The `P`-half of eq. `ordinal`. -/
theorem tendsto_P (P R : ℕ → ℚ → ℚ → ℝ)
    (h00 : ∀ᶠ j in atTop, P j 0 0 = 0 ∧ R j 0 0 = 0)
    (h11 : ∀ᶠ j in atTop, P j 1 1 + R j 1 1 = 1)
    (hP : ∀ u v u' v' : ℚ, u < u' → ∀ᶠ j in atTop, P j u v < P j u' v')
    (hR : ∀ u v u' v' : ℚ, v < v' → ∀ᶠ j in atTop, R j u v < R j u' v')
    (hS : ∀ u v u' v' : ℚ, u + v < u' + v' →
      ∀ᶠ j in atTop, P j u v + R j u v < P j u' v' + R j u' v')
    (u v : ℚ) : Tendsto (fun j => P j u v) atTop (𝓝 ((u : ℝ) / 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- common denominator
  set n : ℕ := u.den * v.den with hn
  set α : ℤ := u.num * v.den with hα
  set β : ℤ := v.num * u.den with hβ
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero u.den_nz v.den_nz)
  have hu : u = (α : ℚ) / n := by
    rw [hα, hn]
    push_cast
    have h1 : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_nz
    have h2 : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_nz
    rw [mul_div_mul_right _ _ h2]
    exact (Rat.num_div_den u).symm
  have hv : v = (β : ℚ) / n := by
    rw [hβ, hn]
    push_cast
    have h1 : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_nz
    rw [mul_comm (u.den : ℚ), mul_div_mul_right _ _ h1]
    exact (Rat.num_div_den v).symm
  set L : ℕ := α.natAbs + β.natAbs + n with hL
  obtain ⟨J, hJ⟩ := exists_nat_gt ((7 * L + 1 : ℝ) / ε)
  have hJpos' : (0 : ℝ) < J := lt_trans (by positivity) hJ
  have hJ1 : 1 ≤ J := by
    have : 0 < J := by exact_mod_cast hJpos'
    omega
  have herr : (7 * L + 1 : ℝ) / J < ε := by
    rw [div_lt_iff₀ hJpos']
    rw [div_lt_iff₀ hε] at hJ
    linarith
  set K : ℕ := 20 * J + 1 with hK
  set M : ℤ := (L + 1) * K + 40 with hM
  have hnKq : (0 : ℚ) < (n : ℚ) * K := by positivity
  let f : ℕ → ℤ → ℤ → ℝ := fun j a b => P j ((a : ℚ) / (n * K)) ((b : ℚ) / (n * K))
  let g : ℕ → ℤ → ℤ → ℝ := fun j a b => R j ((a : ℚ) / (n * K)) ((b : ℚ) / (n * K))
  set S := Finset.Icc (-M) M
  have hall : ∀ᶠ j in atTop, ∀ a ∈ S, ∀ b ∈ S, ∀ a' ∈ S, ∀ b' ∈ S,
      (a < a' → f j a b < f j a' b') ∧ (b < b' → g j a b < g j a' b') ∧
        (a + b < a' + b' → f j a b + g j a b < f j a' b' + g j a' b') := by
    simp only [Filter.eventually_all_finset]
    intro a _ b _ a' _ b' _
    refine (ev_imp fun h => ?_).and ((ev_imp fun h => ?_).and (ev_imp fun h => ?_))
    · apply hP
      exact (div_lt_div_iff_of_pos_right hnKq).2 (by exact_mod_cast h)
    · apply hR
      exact (div_lt_div_iff_of_pos_right hnKq).2 (by exact_mod_cast h)
    · apply hS
      rw [← add_div, ← add_div]
      exact (div_lt_div_iff_of_pos_right hnKq).2 (by exact_mod_cast h)
  filter_upwards [hall, h00, h11] with j hj h0 h1
  have hC : Cmp (f j) (g j) ((L + 1) * K + 40) := by
    have mem : ∀ x : ℤ, -M ≤ x → x ≤ M → x ∈ S := fun x h1 h2 => Finset.mem_Icc.2 ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b a' b' h1 h2 h3 h4 h5 h6 h7 h8 hlt
      exact (hj a (mem _ h1 h2) b (mem _ h3 h4) a' (mem _ h5 h6) b' (mem _ h7 h8)).1 hlt
    · intro a b a' b' h1 h2 h3 h4 h5 h6 h7 h8 hlt
      exact (hj a (mem _ h1 h2) b (mem _ h3 h4) a' (mem _ h5 h6) b' (mem _ h7 h8)).2.1 hlt
    · intro a b a' b' h1 h2 h3 h4 h5 h6 h7 h8 hlt
      exact (hj a (mem _ h1 h2) b (mem _ h3 h4) a' (mem _ h5 h6) b' (mem _ h7 h8)).2.2 hlt
  have hN : Norm (f j) (g j) (n * K) := by
    have e : (((n : ℤ) * K : ℤ) : ℚ) / (n * K) = 1 := by
      push_cast
      exact div_self hnKq.ne'
    refine ⟨?_, ?_, ?_⟩
    · simp only [f]; simpa using h0.1
    · simp only [g]; simpa using h0.2
    · simp only [f, g]; rw [e]; exact h1
  have hLn : n ≤ L := by omega
  have hb := det_bound n K J L hn1 hLn hK hJ1 hC hN α (by omega) (by omega) (β * K)
  have hβK1 : -((L : ℤ) * K) ≤ β * K := by
    have := Int.mul_le_mul_of_nonneg_right (show -(L : ℤ) ≤ β by omega)
      (show (0 : ℤ) ≤ K by omega)
    linarith
  have hβK2 : β * K ≤ (L : ℤ) * K :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hb' := hb (by linarith) (by linarith)
  have eval : f j (α * K) (β * K) = P j u v := by
    simp only [f]
    have hK0 : (K : ℚ) ≠ 0 := by positivity
    have e1 : ((α * K : ℤ) : ℚ) / (n * K) = u := by
      rw [hu]; push_cast; field_simp
    have e2 : ((β * K : ℤ) : ℚ) / (n * K) = v := by
      rw [hv]; push_cast; field_simp
    rw [e1, e2]
  rw [eval] at hb'
  have eu : (u : ℝ) / 2 = α / (2 * n) := by
    rw [hu]; push_cast; ring
  rw [Real.dist_eq, eu]
  exact lt_of_le_of_lt hb' herr

/-- **Eq. `ordinal` of §6.** Under the three-column comparison hypotheses,
`P_j(u,v) → u/2` and `R_j(u,v) → v/2` for all rational `u, v`. -/
theorem three_columns (P R : ℕ → ℚ → ℚ → ℝ)
    (h00 : ∀ᶠ j in atTop, P j 0 0 = 0 ∧ R j 0 0 = 0)
    (h11 : ∀ᶠ j in atTop, P j 1 1 + R j 1 1 = 1)
    (hP : ∀ u v u' v' : ℚ, u < u' → ∀ᶠ j in atTop, P j u v < P j u' v')
    (hR : ∀ u v u' v' : ℚ, v < v' → ∀ᶠ j in atTop, R j u v < R j u' v')
    (hS : ∀ u v u' v' : ℚ, u + v < u' + v' →
      ∀ᶠ j in atTop, P j u v + R j u v < P j u' v' + R j u' v')
    (u v : ℚ) :
    Tendsto (fun j => P j u v) atTop (𝓝 ((u : ℝ) / 2)) ∧
      Tendsto (fun j => R j u v) atTop (𝓝 ((v : ℝ) / 2)) := by
  refine ⟨tendsto_P P R h00 h11 hP hR hS u v, ?_⟩
  exact tendsto_P (fun j a b => R j b a) (fun j a b => P j b a)
    (h00.mono fun j h => ⟨h.2, h.1⟩) (h11.mono fun j h => by linarith)
    (fun a b a' b' h => hR b a b' a' h) (fun a b a' b' h => hP b a b' a' h)
    (fun a b a' b' h => (hS b a b' a' (by linarith)).mono fun j hj => by linarith) v u

/-- **Eq. `ordinal` in the manuscript's notation.** `l j u v i` is the affine cut height at
the `i`-th of three columns `X₁ < X₂ < X₃`, and `γ j = (X₂-X₁)/(X₃-X₁) ∈ (0,1)`. Affinity gives
the middle height as the convex combination of the outer two. Heights respect strict order of
`u` at the first column, of `u+v` at the second, and of `v` at the third (eventually, for any two
fixed rational pairs). With `k = l - l₀₀` and `D = k₁₁(X₂)`, the normalized values
`P = (1-γ) k(X₁)/D` and `R = γ k(X₃)/D` converge to `u/2` and `v/2`. -/
theorem ordinal_heights (l : ℕ → ℚ → ℚ → Fin 3 → ℝ) (γ : ℕ → ℝ)
    (hγ : ∀ j, 0 < γ j ∧ γ j < 1)
    (haff : ∀ j u v, l j u v 1 = (1 - γ j) * l j u v 0 + γ j * l j u v 2)
    (h1 : ∀ u v u' v' : ℚ, u < u' → ∀ᶠ j in atTop, l j u v 0 < l j u' v' 0)
    (h2 : ∀ u v u' v' : ℚ, u + v < u' + v' → ∀ᶠ j in atTop, l j u v 1 < l j u' v' 1)
    (h3 : ∀ u v u' v' : ℚ, v < v' → ∀ᶠ j in atTop, l j u v 2 < l j u' v' 2) (u v : ℚ) :
    Tendsto (fun j => (1 - γ j) * (l j u v 0 - l j 0 0 0) / (l j 1 1 1 - l j 0 0 1)) atTop
        (𝓝 ((u : ℝ) / 2)) ∧
      Tendsto (fun j => γ j * (l j u v 2 - l j 0 0 2) / (l j 1 1 1 - l j 0 0 1)) atTop
        (𝓝 ((v : ℝ) / 2)) := by
  set D := fun j => l j 1 1 1 - l j 0 0 1
  have hD : ∀ᶠ j in atTop, 0 < D j :=
    (h2 0 0 1 1 (by norm_num)).mono fun j hj => by simp only [D]; linarith
  refine three_columns
    (fun j a b => (1 - γ j) * (l j a b 0 - l j 0 0 0) / (l j 1 1 1 - l j 0 0 1))
    (fun j a b => γ j * (l j a b 2 - l j 0 0 2) / (l j 1 1 1 - l j 0 0 1)) ?_ ?_ ?_ ?_ ?_ u v
  · exact Eventually.of_forall fun j => by simp
  · filter_upwards [hD] with j hj
    simp only [D] at hj ⊢
    rw [← add_div, div_eq_one_iff_eq hj.ne', haff j 1 1, haff j 0 0]
    ring
  · intro a b a' b' h
    filter_upwards [hD, h1 a b a' b' h] with j hj hl
    have : 0 < 1 - γ j := by linarith [(hγ j).2]
    simp only [D] at hj ⊢
    apply div_lt_div_of_pos_right _ hj
    nlinarith
  · intro a b a' b' h
    filter_upwards [hD, h3 a b a' b' h] with j hj hl
    have := (hγ j).1
    simp only [D] at hj ⊢
    apply div_lt_div_of_pos_right _ hj
    nlinarith
  · intro a b a' b' h
    filter_upwards [hD, h2 a b a' b' h] with j hj hl
    simp only [D] at hj ⊢
    rw [← add_div, ← add_div]
    apply div_lt_div_of_pos_right _ hj
    rw [haff j a b, haff j a' b'] at hl
    linarith

end BLBC.ThreeCol
