import BLBC.Section7.Quantile
import BLBC.Section6.Main

/-!
# A fixed quantile for the whole sequence

Use η = 1/(200 B (L+1)). The order statistic has index
n − ⌊η n⌋ = ⌈(1−η)n⌉, using just natural-number arithmetic.
-/
namespace BLBC.Sweep
open MeasureTheory Finset Filter Topology Set Classical
noncomputable section

def divisor (B L : ℕ) := 200 * B * (L+1)
def cutoff (B L n : ℕ) := n - n / divisor B L
def largeVel (P : Finset Pt) (w : Pt → Pt) := P.filter fun p => 1 < ‖w p‖

variable {B L Δ t n : ℕ} {P : Finset Pt} {w : Pt → Pt}

lemma divisor_pos (hb : 0 < B) (L : ℕ) : 0 < divisor B L := by unfold divisor; positivity

lemma cutoff_le (B L n : ℕ) : cutoff B L n ≤ n := Nat.sub_le _ _

lemma cutoff_big (hn : 4*B*(L+2*Δ+3) ≤ n) :
    B * ((L+1) * (n - cutoff B L n) + L + 2*Δ + 2) ≤ n-1 := by
  have h : 200 * (B * ((L+1)*(n/divisor B L))) ≤ n := by
    simpa only [divisor,mul_assoc] using Nat.mul_div_le n (divisor B L)
  have he : n - cutoff B L n = n/divisor B L := by
    unfold cutoff
    exact Nat.sub_sub_self (Nat.div_le_self _ _)
  rw [he]
  simp only [mul_add,mul_assoc] at hn h ⊢
  omega

lemma Quantile.few_large (h : Quantile P w (cutoff B L P.card)) :
    200 * (B * ((L+1)*(largeVel P w).card)) ≤ P.card := by
  have htot := card_filter_add_card_filter_not (s := P) (p := fun p => ‖w p‖ ≤ 1)
  simp only [not_le] at htot
  have hl : (largeVel P w).card ≤ P.card / divisor B L := by
    have he := h.1
    unfold largeVel
    unfold cutoff at he
    omega
  calc
    _ = divisor B L * (largeVel P w).card := by unfold divisor; ring
    _ ≤ divisor B L * (P.card/divisor B L) := Nat.mul_le_mul_left _ hl
    _ ≤ _ := Nat.mul_div_le _ _

lemma cutoff_fraction (hb : 0 < B) (hn : 0 < n) {m : ℕ} (hm : m < cutoff B L n) :
    (m:ℝ)/n ≤ 1 - 1/(divisor B L:ℝ) := by
  have hd := divisor_pos hb L
  have he : n / divisor B L < n - m := by unfold cutoff at hm; omega
  have h' := (Nat.div_lt_iff_lt_mul hd).mp he
  have he' : (n:ℝ) < ((n:ℝ) - m) * (divisor B L:ℝ) := by
    rw [← Nat.cast_sub (show m ≤ n from le_trans hm.le (cutoff_le _ _ _))]
    exact_mod_cast h'
  have h₁ : 0 < (divisor B L:ℝ) := by positivity
  have h₂ : 0 < (n:ℝ) := by positivity
  field_simp
  linarith only [he']

theorem normalized_sequence (hp : Pred t) (hu : UnboundedAdmissible L t Δ) :
    ∃ (B : ℕ) (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (w : ℕ → Pt → Pt)
      (ξ : Measure ℝ) (ν : ProbabilityMeasure Pt), 0 < B ∧ ThmBound L t Δ B ∧
      (∀ n, Admissible L t Δ (A n) (D n)) ∧
      (∀ n, IsMotion (A n) (w n) ∧ Quantile (A n) (w n) (cutoff B L (A n).card)) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      (∀ n, ∀ p ∈ A n, p ∈ square) ∧ (∀ n, InjOn Prod.fst (A n : Set Pt)) ∧
      IsProbabilityMeasure ξ ∧ NullSingletonClass ξ ∧ (∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) ∧
      (ν : Measure Pt) = ξ.prod unitVolume ∧
      Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν) := by
  obtain ⟨m,hm⟩ := hp L Δ
  obtain ⟨A,D,w,ξ,ν,ha,hw,hn,hq,hi,hξ,hd,hm',he,ht⟩ := projective_normalization hp hu
  let B := m+1
  have hB : ThmBound L t Δ B := hm.mono (Nat.le_succ _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hn.eventually (eventually_ge_atTop (4*B*(L+2*Δ+3))))
  let φ := fun n => n+N
  have hφ : Tendsto φ atTop atTop := tendsto_add_atTop_nat N
  choose v hv using fun n => normalize_quantile hB (Nat.succ_pos _) (ha (φ n)) (hw (φ n))
    (cutoff_le B L _) (cutoff_big (hN _ (Nat.le_add_left N n)))
  exact ⟨B,A ∘ φ,D ∘ φ,v,ξ,ν,Nat.succ_pos _,hB,fun n => ha _,hv,hn.comp hφ,fun n => hq _,
    fun n => hi _,hξ,hd,hm',he,ht.comp hφ⟩

end
end BLBC.Sweep
