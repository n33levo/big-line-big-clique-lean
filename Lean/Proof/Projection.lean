import Manuscript.Euclidean
import BLBC.Section8.Records
import Paper.Extra.Sweeps

/-! Page 19. The nearest point in the Euclidean zonogon. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1500000
variable {P : Finset Pt}

open Second
abbrev plane := BLBC.Sweep.Manuscript.Euclidean.E
def toPolygon (P : Finset Pt) : (Pt → ℝ) →ₗ[ℝ] WithLp 2 Pt where
  toFun c := plane (point P c)
  map_add' c d := by
    rw [← map_add]
    congr 1
    simp [point, add_mul, Finset.sum_add_distrib, add_div]
  map_smul' a c := by
    simp only [RingHom.id_apply, ← map_smul]
    congr 1
    simp [point, mul_assoc, ← Finset.mul_sum, ← mul_div_assoc]

def zonogon (P : Finset Pt) := plane '' polygon P

lemma zonogon_image (P : Finset Pt) :
    zonogon P = toPolygon P '' Set.Icc (0 : Pt → ℝ) (fun _ => 1) := by
  ext x
  constructor
  · rintro ⟨_,⟨c,hc,rfl⟩,rfl⟩
    let d := fun k => if k ∈ P then c k else (0:ℝ)
    have hd : d ∈ Set.Icc (0 : Pt → ℝ) (fun _ => 1) := by
      constructor
      · intro k
        by_cases h : k ∈ P
        · simpa [d,h] using (hc k h).1
        · simp [d,h]
      · intro k
        by_cases h : k ∈ P
        · simpa [d,h] using (hc k h).2
        · simp [d,h]
    exact ⟨d,hd,congrArg plane (point_eq (fun k hk => ite_eq_left hk))⟩
  · rintro ⟨c,hc,rfl⟩
    exact ⟨_,⟨c,(fun k _ => ⟨hc.1 k,hc.2 k⟩),rfl⟩,rfl⟩

lemma zonogon_compact (P : Finset Pt) : IsCompact (zonogon P) := by
  rw [zonogon_image]
  apply isCompact_Icc.image
  change Continuous (fun c => plane (point P c))
  exact plane.toLinearMap.continuous_of_finiteDimensional.comp (by unfold point; fun_prop)

lemma zonogon_convex (P : Finset Pt) : Convex ℝ (zonogon P) := by
  rw [zonogon_image]
  exact (convex_Icc _ _).linear_image _

lemma minimum (P : Finset Pt) (x : Pt) :
    ∃ z ∈ zonogon P, ‖plane x - z‖ = ⨅ w : zonogon P, ‖plane x - w.val‖ := by
  have hn : (zonogon P).Nonempty :=
    ⟨_,_,⟨0,fun _ _ => by simp,rfl⟩,rfl⟩
  exact exists_norm_eq_iInf_of_complete_convex hn (zonogon_compact P).isComplete
    (zonogon_convex P) _

def nearest (P : Finset Pt) (x : Pt) := plane.symm (minimum P x).choose

lemma nearest_spec (P : Finset Pt) (x : Pt) :
    nearest P x ∈ polygon P ∧ ∀ y ∈ polygon P, ‖plane x - plane (nearest P x)‖ ≤ ‖plane x - plane y‖ := by
  obtain ⟨⟨z,hz,he⟩,hm⟩ := (minimum P x).choose_spec
  constructor
  · simpa [nearest,← he] using hz
  · intro y hy
    rw [nearest,LinearEquiv.apply_symm_apply,hm]
    exact ciInf_le (f := fun w : zonogon P => ‖plane x - w.val‖)
      ⟨0, forall_mem_range.mpr fun _ => norm_nonneg _⟩
      (⟨plane y,y,hy,rfl⟩ : zonogon P)

lemma nearest_self {x : Pt} (hx : x ∈ polygon P) : nearest P x = x := by
  have he := (nearest_spec P x).2 x hx
  rw [sub_self,norm_zero] at he
  have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  exact plane.injective he.symm

lemma nearest_lipschitz (P : Finset Pt) (x y : Pt) :
    ‖plane (nearest P x) - plane (nearest P y)‖ ≤ ‖plane x - plane y‖ := by
  let p := (minimum P x).choose
  let q := (minimum P y).choose
  have h (z : Pt) := (norm_eq_iInf_iff_real_inner_le_zero (zonogon_convex P)
    (minimum P z).choose_spec.1).mp (minimum P z).choose_spec.2
  have a : inner ℝ (plane x - p) (q - p) ≤ 0 := h x _ (minimum P y).choose_spec.1
  have b : inner ℝ (plane y - q) (p - q) ≤ 0 := h y _ (minimum P x).choose_spec.1
  have he : ‖p - q‖ ^ 2 ≤ inner ℝ (plane x - plane y) (p - q) := by
    rw [← real_inner_self_eq_norm_sq]
    rw [← neg_sub p q,inner_neg_right] at a
    rw [inner_sub_left] at a b
    rw [inner_sub_left,inner_sub_left]
    linarith
  have hc := he.trans (real_inner_le_norm (plane x - plane y) (p - q))
  rw [nearest,nearest,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  change ‖p - q‖ ≤ _
  nlinarith [norm_nonneg (plane x - plane y)]

lemma projection_estimate (P : Finset Pt) (x y : Pt) :
    dist (nearest P x) (nearest P y) ≤ 2 * dist x y := by
  have h : ∀ z : Pt, ‖z‖ ≤ ‖plane z‖ ∧ ‖plane z‖ ≤ 2*‖z‖ := by
    intro z
    have e : ‖plane z‖^2 = z.1^2+z.2^2 := BLBC.Sweep.Manuscript.Euclidean.norm_sq _
    have a : |z.1| ≤ ‖z‖ := le_max_left _ _
    have b : |z.2| ≤ ‖z‖ := le_max_right _ _
    constructor
    · rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
      constructor
      · nlinarith [sq_abs z.1,sq_nonneg z.2,norm_nonneg (plane z)]
      · nlinarith [sq_abs z.2,sq_nonneg z.1,norm_nonneg (plane z)]
    · have ha := pow_le_pow_left₀ (abs_nonneg _) a 2
      have hb := pow_le_pow_left₀ (abs_nonneg _) b 2
      rw [sq_abs] at ha hb
      nlinarith [sq_nonneg ‖z‖,norm_nonneg z]
  rw [dist_eq_norm,dist_eq_norm]
  have e := nearest_lipschitz P x y
  rw [← map_sub,← map_sub] at e
  exact (h _).1.trans (e.trans (h _).2)

lemma projected_lipschitz (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square)
    (hn : 2 ≤ P.card) (i : Test) :
    LipschitzWith (bound i) (fun z => Second.potential P (test i) (nearest P z)) := by
  have hf := test_lip i
  rw [lipschitzOnWith_iff_dist_le_mul] at hf
  simp only [Real.dist_eq] at hf
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq]
  have h := Sweep.Paper.abscissa_bound (lip i).coe_nonneg hf (C := ‖test i‖)
    (fun x _ => by rw [← Real.norm_eq_abs]; exact (test i).norm_coe_le_norm _) hx hs hn
    (nearest_spec P x).1 (nearest_spec P y).1
  refine h.trans ((mul_le_mul_of_nonneg_left (projection_estimate P x y)
    (by positivity : 0 ≤ ‖test i‖ + 2 * (lip i:ℝ))).trans ?_)
  rw [bound]
  push_cast
  exact le_of_eq (by ring)

end
end BLBC.Sweep.Local.Paper
