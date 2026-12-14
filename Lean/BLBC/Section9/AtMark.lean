import BLBC.Section9.ScaleSeparator

/-!
# The test potential equals the strict prefix count at the actual mark
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

variable {P : Finset Pt} {L R : ℕ}

lemma foot_potential (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square)
    (hn : 2 ≤ P.card) (l : Pt) (i : Test) :
    extension P i (foot P l) = trueSum P l (test i) / P.card := by
  obtain ⟨a,b,h⟩ := Second.cut_tile hx hn l.swap
  have hp : foot P l ∈ polygon P := ⟨_,h.2.1,rfl⟩
  rw [extension,← (extension_exists _ _).choose_spec.2 hx hs hn hp,foot]
  unfold indicatorAt
  rw [Second.potential_eq hx h,trueSum_eq hx]
  rfl

lemma at_mark (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square)
    (hn : 2 ≤ P.card) (hR : 0 < R) (p : Index) (D : SimpleGraph Pt) (v : Pt → Pt) (q : Pt)
    (i : Test) : blow i (raw P D v q) R (tagAt P R q p) =
      Local.centered P q i R (joinLine p.1 p.2).swap := by
  have hp : 0 < P.card := by omega
  have he : back P.card R q (tagAt P R q p) = foot P (joinLine p.1 p.2).swap := by
    rw [foot_join hx,back,tagAt,site,smul_inv_smul₀ (by positivity : (R:ℝ) ≠ 0),offset_zoom hp]
  rw [raw_blow,he,foot_potential hx hs hn,Local.centered,mul_sub,
    mul_div_cancel₀ _ (by positivity : (P.card:ℝ) ≠ 0),div_eq_inv_mul]

namespace Scene
variable {ξ : Measure ℝ} {ω : Process} {φ : ℕ → ℕ} (s : Scene ξ ω φ)

def tag (s : Scene ξ ω φ) (k n : ℕ) (p : Index) :=
  tagAt (s.P n) (φ k).factorial (s.q n) p

lemma marks_estimate (i : Probe) {K : Set Pt} (hK : IsCompact K) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in atTop, ∀ᶠ n in along, ∀ p : Index, s.tag k n p ∈ K →
      dist (effect ξ i (s.tag k n p)) (Local.centered (s.P n) (s.q n) (.inl i)
        (φ k).factorial (joinLine p.1 p.2).swap) < δ := by
  have he := half_pos hd
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (s.gradients_lim (.inl i) K hK) _ he] with k hk
  have hR := Nat.factorial_pos (φ k)
  have hu := blow_convergence s.conv hR (.inl i) K hK
  filter_upwards [s.large,(Metric.tendstoUniformlyOn_iff.mp hu _ he).filter_mono along_le]
    with n hn h p hp
  rw [← at_mark (s.inj n) (s.unit n) hn hR p (s.D n) (s.v n)]
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (hk _ hp) (h _ hp)).trans_eq (add_halves δ))

end Scene

end
end BLBC.Sweep.Layers

