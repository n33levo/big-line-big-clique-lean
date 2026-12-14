import Paper.Nearest

/-! §10.1. The nearest-point extension and the exact local limit of U. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset BLBC.Sweep.Local.Manuscript
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1500000
variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}
  {P J : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {r : ℕ × ℕ}

open Second
def projected (P : Finset Pt) (i : Test) (x : Pt) :=
  Second.potential P (test i) (nearest P x)

def magnified (P : Finset Pt) (q : Pt) (i : Test) (z : Pt) :=
  (P.card : ℝ) * (projected P i (atOffset P.card q z) - projected P i q)

lemma projected_lip (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square)
    (hn : 2 ≤ P.card) (i : Test) (x y : Pt) :
    |projected P i x - projected P i y| ≤ (bound i : ℝ) * ‖plane x - plane y‖ := by
  obtain ⟨hl,he⟩ := (extension_exists P i).choose_spec
  have hg := he hx hs hn
  unfold projected
  rw [hg (nearest_spec P x).1,hg (nearest_spec P y).1,← Real.dist_eq]
  refine (hl.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
    (le_trans ?_ (nearest_lipschitz P x y)) (by positivity))
  rw [dist_eq_norm,← map_sub]
  generalize nearest P x - nearest P y = z
  have he : ‖plane z‖^2 = z.1^2+z.2^2 := BLBC.Sweep.Manuscript.Euclidean.norm_sq _
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  constructor
  · nlinarith [sq_abs z.1, sq_nonneg z.2,norm_nonneg (plane z)]
  · nlinarith [sq_abs z.2, sq_nonneg z.1,norm_nonneg (plane z)]

lemma magnified_zero (P : Finset Pt) (q : Pt) (i : Test) :
    magnified P q i 0 = 0 := by simp [magnified,atOffset]

lemma magnified_lip (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square)
    (hn : 2 ≤ P.card) (q : Pt) (i : Test) (x y : Pt) :
    |magnified P q i x - magnified P q i y| ≤ (bound i : ℝ) * ‖plane x - plane y‖ := by
  have hp : (0:ℝ) < P.card := by exact_mod_cast (show 0 < P.card by omega)
  rw [magnified,magnified,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left (projected_lip hx hs hn i _ _) hp.le).trans ?_
  rw [← map_sub,atOffset,atOffset,add_sub_add_left_eq_sub,← smul_sub,
    map_smul,norm_smul,norm_inv,Real.norm_natCast,map_sub]
  apply le_of_eq
  field_simp

lemma same_window (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    {δ : ℝ} (hd : 0 < δ) (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ polygon (A n))
    {K : Set Pt} (hk : IsCompact K) :
    ∀ᶠ n in atTop, ∀ q ∈ Q, ∀ i : Test,
      EqOn (signals (A n) q i).val (magnified (A n) q i) K := by
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn (continuous_id.continuousOn)
  filter_upwards [bounded_windows hn hd hin R,hin,hn.eventually (eventually_ge_atTop 2)]
    with n hwin hq hn' q hmem i x hx'
  have h₀ := hq (self_subset_cthickening Q hmem)
  have h₁ := hwin q hmem x (hR _ hx')
  rw [signal_formula i (hx n) (hs n) hn' h₀ h₁,magnified,projected,projected,
    nearest_self h₁,nearest_self h₀]

theorem projected_iff (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    {δ : ℝ} (hd : 0 < δ) (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ polygon (A n))
    {q : ℕ → Pt} (hq : ∀ n, q n ∈ Q) {K : Set Pt} (hk : IsCompact K)
    (i : Test) (u : Pt → ℝ) :
    TendstoUniformlyOn (fun n => (signals (A n) (q n) i).val) u atTop K ↔
    TendstoUniformlyOn (fun n => magnified (A n) (q n) i) u atTop K := by
  have e := same_window hx hs hn hd hin hk
  exact ⟨fun h => h.congr (e.mono fun n hn => hn _ (hq n) i),
    fun h => h.congr (e.mono fun n hn => (hn _ (hq n) i).symm)⟩

end
end BLBC.Sweep.Local.Paper
