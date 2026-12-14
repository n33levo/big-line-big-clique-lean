import Paper.Step
import Manuscript.Fatou
import BLBC.Section8.LocalFormulas

/-! Page 22. Apply (5.5) at each centre before taking any expectations.
Control the terminal value and the sum of absolute increments separately. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset BLBC.Sweep.Local.Manuscript
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 500000
variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}
  {P J : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {r : ℕ × ℕ}
open BLBC.Sweep.Manuscript.First


lemma mean_difference (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hn : 0 < n) (hr : 0 < R) (x y : Pt) :
    (∫ q, |Manuscript.weight n R x q - Manuscript.weight n R y q| ∂(m : Measure Pt)) ≤ slopeCost Q n R * dist x y := by
  have hi := weight_integrable m n R
  have h : ∀ q, (Manuscript.weight n R x - Manuscript.weight n R y) q ≠ 0 → q ∈ reaches n R x ∪ reaches n R y := by
    intro q h
    by_cases h' : Manuscript.weight n R x q = 0
    · exact Or.inr (reaches_of_ne hr (fun h'' => h (by simp [h',h''])))
    exact Or.inl (reaches_of_ne hr h')
  have he : 0 ≤ ∫ q, |Manuscript.weight n R x q - Manuscript.weight n R y q| ∂(m : Measure Pt) :=
    integral_nonneg fun _ => abs_nonneg _
  rw [← abs_of_nonneg he,← Real.norm_eq_abs,← setIntegral_univ]
  refine (supported_bound (E := Set.univ) ((hi x).sub (hi y)).abs
    ((reaches_meas _ _ _).union (reaches_meas _ _ _))
    (fun z hz => h z (fun he => hz (abs_eq_zero.mpr he)))
    (C := (R:ℝ)⁻¹ * n * dist x y)
    (fun q => by simpa only [Pi.sub_apply,Real.norm_eq_abs,abs_abs,Real.dist_eq] using weight_lip n R x y q)
    (by positivity)).trans ?_
  rw [slopeCost,mul_assoc (2 * cost Q n R)]
  exact mul_le_mul_of_nonneg_right ((measureReal_union_le _ _).trans
    ((add_le_add (reaches_bound hm hv hn R x) (reaches_bound hm hv hn R y)).trans_eq
      (two_mul _).symm)) (by positivity : 0 ≤ (R:ℝ)⁻¹ * n * dist x y)

lemma variation (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hn : 0 < n) (hr : 0 < R) (z : ℕ → Pt) (k : ℕ)
    (hz : (∑ j ∈ Finset.range k, ‖z (j+1)-z j‖) ≤ Real.sqrt 2) :
    let s := fun j => Manuscript.weight n R (z j)
    let V := fun q => s k q + ∑ j ∈ Finset.range k, |s (j+1) q - s j q|
    Integrable V (m : Measure Pt) ∧
    (∫ q, V q ∂(m : Measure Pt)) ≤ cost Q n R + slopeCost Q n R * Real.sqrt 2 := by
  intro s V
  have hi (j) : Integrable (s j) (m : Measure Pt) := weight_integrable _ _ _ _
  have hj (j) : Integrable (fun q => |s (j+1) q - s j q|) (m : Measure Pt) :=
    ((hi _).sub (hi _)).abs
  have ht : (∫ q, s k q ∂(m : Measure Pt)) ≤ cost Q n R := by
    simpa only [meanWeight,setIntegral_univ,s] using mean_bound hm hv Set.univ hn hr (z k)
  have hu := integrable_finsetSum (Finset.range k) (fun j _ => hj j)
  refine ⟨(hi k).add hu,?_⟩
  unfold V
  rw [integral_add (hi _) hu,integral_finsetSum _ (fun j _ => hj j)]
  apply add_le_add ht
  apply le_trans _ (mul_le_mul_of_nonneg_left hz (slope_nn Q n R))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← dist_eq_norm]
  exact mean_difference hm hv hn hr _ _

def deficit (P J : Finset Pt) (i : Pt) (B R : ℕ) (q : Pt) :=
  let F := fun j => Manuscript.weight P.card R (Second.origin P i j) q
  (∑ j ∈ J, F j) - B * (∑ j ∈ J, if ¬ Visible P i j then F j else 0)

lemma deficit_int (m : ProbabilityMeasure Pt) (P J : Finset Pt) (i : Pt) (B R : ℕ) :
    Integrable (deficit P J i B R) (m : Measure Pt) := by
  have hi (j) := weight_integrable m P.card R (Second.origin P i j)
  have hj (j) : Integrable (fun q => if ¬ Visible P i j then Manuscript.weight P.card R
      (Second.origin P i j) q else 0) (m : Measure Pt) := by
    by_cases h : Visible P i j <;> simp [h,hi]
  exact (integrable_finsetSum _ fun j _ => hi j).sub
    ((integrable_finsetSum _ fun j _ => hj j).const_mul _)

lemma anchor (hm' : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hs : ∀ x ∈ P, x ∈ square)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P Del)
    (hi : i ∈ P) (hQ : BlockerClosed P J) (hr : ∀ x ∈ J, X P i < X P x)
    (hR : 0 < R) :
    (∫ q, max (deficit P J i B R q) 0 ∂(m : Measure Pt)) ≤ B * (1+(Δ:ℝ)) *
      (cost Q P.card R + slopeCost Q P.card R * Real.sqrt 2) := by
  have hn := card_pos.mpr (show P.Nonempty from ⟨i,hi⟩)
  rcases J.eq_empty_or_nonempty with rfl|hne
  · simp [deficit]
    have := cost_nn Q P.card R
    have := slope_nn Q P.card R
    positivity
  obtain ⟨k,a,r,hm,ha',hr'⟩ := BLBC.Sweep.Manuscript.enumerate (J.image (slope P i)) (hne.image _)
  let f (x : Pt) := r (slope P i x)
  let q := Submission.mark P (X P) i (step P Prod.fst)
  let z := fun j => q (a j)
  let W := fun j => Manuscript.weight P.card R (z j)
  let V := fun y => W k y + ∑ j ∈ Finset.range k, |W (j+1) y - W j y|
  have h₁ (x) (hx : x ∈ P) : x.1 ∈ Set.Icc (0:ℝ) 1 := (hs x hx).1
  obtain ⟨hI,hE⟩ := variation hm' hv hn hR z k
    (Submission.eq_5_6 P (X P) i _ (step_norm h₁) a k ha')
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hE (by positivity :
    (0:ℝ) ≤ B * (1+(Δ:ℝ))))
  rw [← integral_const_mul]
  refine integral_mono ((deficit_int m P J i B R).sup (integrable_const (0:ℝ)))
    (hI.const_mul _) fun y => max_le ?_ ?_
  · let F := fun x => Manuscript.weight P.card R (q (slope P i x)) y
    let s := fun j => W j y
    have hf (x) (hx : x ∈ J) : f x ∈ Finset.range (k+1) := mem_range.mpr
      (Nat.lt_succ_of_le (hr' _ (mem_image_of_mem _ hx)).1)
    have hF (x) (hx : x ∈ J) : F x = s (f x) := by
      unfold s W z f
      rw [(hr' _ (mem_image_of_mem _ hx)).2]
    have h := Submission.eq_5_5 (m := k) hB hb ha hi hQ (X P) (X_mix P) hr r hm s
      (fun _ _ => tent_nn _)
    let G (j) := J.filter fun x => f x = j
    have hg (j) : (∑ x ∈ G j, F x) = (G j).card * s j := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun x hx => (hF x (mem_filter.mp hx).1).trans (congrArg s (mem_filter.mp hx).2)
    have hh (j) : (∑ x ∈ G j, if ¬ Visible P i x then F x else 0) =
        ((G j).filter fun x => ¬ Visible P i x).card * s j := by
      rw [← sum_filter,← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro x hx
      obtain ⟨hx',he⟩ := mem_filter.mp (mem_filter.mp hx).1
      exact (hF x hx').trans (congrArg s he)
    have hp : (0:ℝ) < B := by positivity
    have hd : (∑ x ∈ J, F x) - B * (∑ x ∈ J, if ¬ Visible P i x then F x else 0) =
        B * ∑ j ∈ Finset.range (k+1), s j * (((G j).card:ℝ)/B -
          ((G j).filter fun x => ¬ Visible P i x).card) := by
      rw [← sum_fiberwise_of_maps_to hf F, ← sum_fiberwise_of_maps_to hf
        (fun x => if ¬ Visible P i x then F x else 0),mul_sum,← sum_sub_distrib,mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [hg j,hh j]
      field_simp
    have he : deficit P J i B R y = (∑ x ∈ J, F x) -
        B * (∑ x ∈ J, if ¬ Visible P i x then F x else 0) := by
      simp only [F,q,deficit,mark_eq,origin_under,Second.point]
    rw [he,hd,mul_assoc]
    exact mul_le_mul_of_nonneg_left h hp.le
  · exact mul_nonneg (by positivity)
      (add_nonneg (tent_nn _) (sum_nonneg fun _ _ => abs_nonneg _))

end
end BLBC.Sweep.Local.Paper
