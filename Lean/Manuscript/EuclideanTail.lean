import Manuscript.EuclideanCount
import Manuscript.Tightness

/-! Absolute constants in the Euclidean form of Lemma 8.2. The threshold
for the thin strips can shrink by a factor of two on changing the unit
normal. Every Euclidean tube is contained in the corresponding product tube. -/
namespace BLBC.Sweep.Manuscript.Euclidean
open MeasureTheory Filter Topology Set Finset Classical
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1100000
variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {w : ℕ → Pt → Pt}
  {ξ : Measure ℝ} [NullSingletonClass ξ] {ν : ProbabilityMeasure Pt} {L Δ t B : ℕ}

lemma lower (p : Pt) : ‖p‖ ≤ ‖E p‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  constructor <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    rw [sq_abs,norm_sq] <;> linarith [sq_nonneg p.1,sq_nonneg p.2]

lemma upper (p : Pt) : ‖E p‖ ≤ 2 * ‖p‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq,mul_pow]
  have ha : |p.1| ≤ ‖p‖ := by rw [Prod.norm_def,Real.norm_eq_abs]; exact le_max_left _ _
  have hb : |p.2| ≤ ‖p‖ := by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]; exact le_max_right _ _
  nlinarith [sq_le_sq.mpr (ha.trans (le_abs_self _)),sq_le_sq.mpr (hb.trans (le_abs_self _))]

lemma narrow_euclidean (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hq : ∀ n, ∀ p ∈ A n, p ∈ square) (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (ht : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν)) (C : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ p ∈ A n, ∀ v : Pt, ‖E v‖ = 1 →
      C * (narrow (A n) p v δ).card ≤ (A n).card := by
  obtain ⟨δ,hd,h⟩ := narrow_card hn hq he ht C
  refine ⟨δ/2,by positivity,?_⟩
  filter_upwards [h] with n h p hp v hv
  have hl : 1 ≤ 2 * ‖v‖ := hv ▸ upper v
  have hv' : 0 < ‖v‖ := by linarith
  refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    (h p hp _ (BLBC.Sweep.unitV_norm hv'))
  intro x hx
  obtain ⟨hx,hxs,hxv⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,hxs,?_⟩
  change |det2 (BLBC.Sweep.unitV v) (x-p)| ≤ δ
  rw [BLBC.Sweep.unitV,det2_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hv'),inv_mul_le_iff₀ hv']
  change |det2 v (x-p)| ≤ δ/2 at hxv
  nlinarith

theorem tail_count {η : ℝ} (hη : 0 < η) (hη' : η < 1/(100*(B:ℝ)*(L+1))) (hB : ThmBound L t Δ B) (hb : 0 < B)
    (ha : ∀ n, Admissible L t Δ (A n) (D n))
    (hw : ∀ n, IsMotion (A n) (w n) ∧ Quantile (A n) (w n) (orderStat (A n).card η))
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hq : ∀ n, ∀ p ∈ A n, p ∈ square) (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (ht : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν)) (C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, C * (fast (A n) (w n) K).card ≤ (A n).card := by
  obtain ⟨δ,hd,hs⟩ := narrow_euclidean hn hq he ht (4*B)
  let m := C*(2*B*L)
  obtain ⟨γ,hg,hu⟩ := small_tube he ht (show (0:ℝ) < 1/((m:ℝ)+1) by positivity)
  refine ⟨4/(γ*δ),by positivity,?_⟩
  filter_upwards [hs,hu,hn.eventually (eventually_ge_atTop (8*(B*(2*Δ+2)+1)))] with n hs' hu' hn'
  have hp : 0 < (A n).card := lt_of_lt_of_le (by positivity) hn'
  have hq' := (hw n).2
  have h := eq_8_2_for_eta hB hb (ha n) hn' (hq n)
    hη hη' (hw n).1 hq' hd hg hs'
  rw [finite_tube _ hp] at hu'
  let N := (((A n) ×ˢ (A n)).filter fun z => dist z.1 z.2 ≤ γ).card
  have hcomp : (((A n) ×ˢ (A n)).filter fun z => dist (E z.1) (E z.2) ≤ γ).card ≤ N := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hz,?_⟩
    rw [dist_eq_norm,← map_sub] at h
    rw [dist_eq_norm]
    exact (lower _).trans h
  have hm : (m:ℝ) * N ≤ ((A n).card : ℝ)^2 := by
    have h' := (div_lt_div_iff₀ (by positivity : (0:ℝ) < ((A n).card:ℝ)^2)
      (by positivity : (0:ℝ) < m+1)).mp hu'
    change (N:ℝ)*_ < _ at h'
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hm' : m*N ≤ (A n).card^2 := by exact_mod_cast hm
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left C h).trans ?_
  rw [← mul_assoc, ← sq]
  exact le_trans (Nat.mul_le_mul_left m hcomp) hm'

end
end BLBC.Sweep.Manuscript.Euclidean
