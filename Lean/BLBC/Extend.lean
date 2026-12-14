import BLBC.Anchor
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Lemma 2.1: projectivity propagates from a large convex restriction

If a motion of an admissible configuration is projective on a convex restriction `Q` with
`|Q| ≥ B₀ (Δ + L + 1)`, then it is projective everywhere.

Proof (as in the manuscript): subtract the projective field; take a point `x` with nonzero
residual velocity at least distance from `conv Q`; by the anchor inequality it is hidden from
at least `L + 1` points of `Q`, which do not all lie on one line through `x`; every blocker is
strictly nearer to `conv Q`, so has zero residual velocity; equation `(2.1)` then forces the
velocity of `x` to be parallel to two independent directions, hence zero.
-/

namespace BLBC

open Set Metric

/-- Every infinitesimal projective field `(2.2)` is a motion of every configuration. -/
theorem isMotion_projField (P : Finset Pt) (d₁ d₂ a₁₁ a₁₂ a₂₁ a₂₂ e₁ e₂ : ℝ) :
    IsMotion P (projField d₁ d₂ a₁₁ a₁₂ a₂₁ a₂₂ e₁ e₂) := by
  intro i _ j _ s _ θ _ _ hs
  subst hs
  unfold det2 projField
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  ring

/-- Motions form a vector space; we only need closure under subtraction. -/
theorem IsMotion.sub {P : Finset Pt} {w W : Pt → Pt} (hw : IsMotion P w) (hW : IsMotion P W) :
    IsMotion P (fun x => w x - W x) := by
  intro i hi j hj s hs θ h0 h1 hsij
  have h1' := hw i hi j hj s hs θ h0 h1 hsij
  have h2' := hW i hi j hj s hs θ h0 h1 hsij
  unfold det2 at h1' h2' ⊢
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    at h1' h2' ⊢
  linear_combination h1' - h2'

/-- **Lemma 2.1.** -/
theorem extend {L t Δ B₀ : ℕ} (hB₀ : ThmBound L t Δ B₀) (hB₀pos : 0 < B₀)
    {P : Finset Pt} {Del : SimpleGraph Pt} (hadm : Admissible L t Δ P Del)
    {Q : Finset Pt} (hQ : ConvexRestriction P Q) (hQcard : B₀ * (Δ + L + 1) ≤ Q.card)
    {w : Pt → Pt} (hw : IsMotion P w) (hproj : IsProjectiveOn Q w) : IsProjectiveOn P w := by
  classical
  obtain ⟨hL, hD, hno⟩ := hadm
  have hQbc := hQ.blockerClosed
  obtain ⟨d₁, d₂, a₁₁, a₁₂, a₂₁, a₂₂, e₁, e₂, hW⟩ := hproj
  -- the residual motion
  set W := projField d₁ d₂ a₁₁ a₁₂ a₂₁ a₂₂ e₁ e₂ with hWdef
  set r : Pt → Pt := fun x => w x - W x with hrdef
  have hr : IsMotion P r := hw.sub (isMotion_projField P _ _ _ _ _ _ _ _)
  have hrQ : ∀ x ∈ Q, r x = 0 := fun x hx => by simp [hrdef, hW x hx]
  suffices h : ∀ x ∈ P, r x = 0 by
    exact ⟨d₁, d₂, a₁₁, a₁₂, a₂₁, a₂₂, e₁, e₂, fun x hx => sub_eq_zero.1 (h x hx)⟩
  -- the convex hull of `Q`
  obtain ⟨hQP, C₀, hC₀, hiff⟩ := hQ
  have hQne : Q.Nonempty := by
    rw [← Finset.card_pos]
    have : 0 < B₀ * (Δ + L + 1) := Nat.mul_pos hB₀pos (Nat.succ_pos _)
    omega
  set C := convexHull ℝ (Q : Set Pt) with hCdef
  have hCcpt : IsCompact C := (Q.finite_toSet).isCompact_convexHull ℝ
  have hCne : C.Nonempty := (Finset.coe_nonempty.2 hQne).mono (subset_convexHull ℝ _)
  have hCsub : C ⊆ C₀ := convexHull_min (fun x hx => (hiff x (hQP hx)).1 hx) hC₀
  -- points of `P` outside `Q` have positive distance to the hull
  have hout : ∀ x ∈ P, x ∉ Q → 0 < infDist x C := fun x hxP hxQ =>
    (hCcpt.isClosed.notMem_iff_infDist_pos hCne).1
      (fun hxC => hxQ ((hiff x hxP).2 (hCsub hxC)))
  -- `dist(s, C) ≤ (1 - θ) dist(p, C)` for `s = (1 - θ) p + θ q`, `q ∈ C`
  have hshrink : ∀ x q : Pt, q ∈ C → ∀ θ : ℝ, 0 < θ → θ < 1 →
      infDist ((1 - θ) • x + θ • q) C ≤ (1 - θ) * infDist x C := by
    intro x q hq θ h0 h1
    obtain ⟨c, hc, hcd⟩ := hCcpt.exists_infDist_eq_dist hCne x
    have hc' : (1 - θ) • c + θ • q ∈ C :=
      (convex_convexHull ℝ _) hc hq (by linarith) h0.le (by ring)
    calc infDist ((1 - θ) • x + θ • q) C
        ≤ dist ((1 - θ) • x + θ • q) ((1 - θ) • c + θ • q) := infDist_le_dist_of_mem hc'
      _ = (1 - θ) * dist x c := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
            Real.norm_eq_abs, abs_of_pos (by linarith)]
      _ = (1 - θ) * infDist x C := by rw [hcd]
  -- a counterexample of least distance to the hull
  by_contra hcon
  push Not at hcon
  set Bad := P.filter (fun x => r x ≠ 0) with hBad
  have hBadne : Bad.Nonempty := by
    obtain ⟨x, hx, hrx⟩ := hcon
    exact ⟨x, Finset.mem_filter.2 ⟨hx, hrx⟩⟩
  obtain ⟨x, hxBad, hxmin⟩ := Finset.exists_min_image Bad (fun y => infDist y C) hBadne
  obtain ⟨hxP, hrx⟩ := Finset.mem_filter.1 hxBad
  have hxQ : x ∉ Q := fun h => hrx (hrQ x h)
  have hxpos := hout x hxP hxQ
  -- the anchor inequality gives at least `L + 1` hidden partners in `Q`
  obtain ⟨H, hHQ, hHhid, hHcard⟩ := anchor hB₀ hL hD hno hxP hQbc hxQ
  have hdiv : Δ + L + 1 ≤ Q.card / B₀ :=
    (Nat.le_div_iff_mul_le hB₀pos).2 (by rw [mul_comm]; exact hQcard)
  have hHL : L + 1 ≤ H.card := by omega
  -- each hidden partner `q` forces `det(q - x, r x) = 0`
  have hkey : ∀ q ∈ H, det2 (q - x) (r x) = 0 := by
    intro q hq
    have hqQ := hHQ hq
    obtain ⟨s, hsP, hsseg⟩ : ∃ s ∈ P, s ∈ openSegment ℝ x q := by
      have := hHhid q hq
      unfold Visible at this
      push Not at this
      exact this
    obtain ⟨θ, h0, h1, hs⟩ := mem_openSegment_iff'.1 hsseg
    have hrs : r s = 0 := by
      by_contra hrs
      have hsBad : s ∈ Bad := Finset.mem_filter.2 ⟨hsP, hrs⟩
      have h1' := hxmin s hsBad
      have h2' := hshrink x q (subset_convexHull ℝ _ (Finset.mem_coe.2 hqQ)) θ h0 h1
      rw [← hs] at h2'
      nlinarith [mul_pos h0 hxpos]
    have hmot := hr x hxP q (hQP hqQ) s hsP θ h0 h1 hs
    rw [hrs, hrQ q hqQ, smul_zero, sub_zero, zero_sub, det2_neg_right, det2_smul_right,
      neg_eq_zero] at hmot
    exact (mul_eq_zero.1 hmot).resolve_left (by linarith)
  -- the hidden partners are not all on one line through `x`
  by_cases hpar : ∀ q ∈ H, ∀ q' ∈ H, det2 (q - x) (q' - x) = 0
  · obtain ⟨q₀, hq₀⟩ : H.Nonempty := Finset.card_pos.1 (by omega)
    have hq₀x : q₀ ≠ x := fun h => hxQ (h ▸ hHQ hq₀)
    have hcol : Collinear ℝ ((insert x H : Finset Pt) : Set Pt) := by
      apply collinear_of_det2 (p := x) (v := q₀ - x) (by simp) (sub_ne_zero.2 hq₀x)
      intro q hq
      rw [Finset.coe_insert, Set.mem_insert_iff] at hq
      rcases hq with rfl | hq
      · rw [sub_self]; unfold det2; simp
      · exact hpar q₀ hq₀ q hq
    have hcard := hL _ (Finset.insert_subset hxP (hHQ.trans hQP)) hcol
    rw [Finset.card_insert_of_notMem (fun h => hxQ (hHQ h))] at hcard
    omega
  · push Not at hpar
    obtain ⟨q, hq, q', hq', hdet⟩ := hpar
    exact hrx (eq_zero_of_det2 hdet (hkey q hq) (hkey q' hq'))

end BLBC
