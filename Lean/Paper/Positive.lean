import Paper.Variation
/-! Fix a rational rectangle of the abscissas. Restrict each anchor's
partners before the weighted count. Bracketing continuous functions
permit passage to a discontinuous rectangle test under weak convergence. -/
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
open BLBC.Sweep.Manuscript.First
open BLBC.Sweep.Paper
open BLBC.Sweep.Paper renaming rect → rankBox
variable {f g : C(Ends,ℝ)}

def bucket (P : Finset Pt) (i : Pt) (p : ℕ) (r : ℕ × ℕ) :=
  (partners P i).filter fun j => (X P i,X P j) ∈ rankBox p r

lemma bucket_closed (P : Finset Pt) (i : Pt) (p : ℕ) (r : ℕ × ℕ) :
    BlockerClosed P (bucket P i p r) := by
  by_cases h : bin p (X P i) = r.1
  · have e : bucket P i p r = band P 0 p i (0,r.2) := by
      ext j
      simp [bucket,band,tag,rankBox,label,Prod.ext_iff,h,show ∀ x, bin 0 x = 0 by simp [bin]]
    rw [e]
    exact band_closed _ _ _ _ _
  · have e : bucket P i p r = ∅ := by
      ext j
      simp [bucket,rankBox,label,Prod.ext_iff,h]
    rw [e]
    exact ⟨empty_subset _,by simp⟩

def err (P : Finset Pt) (p : ℕ) (r : ℕ × ℕ) (B R : ℕ) (q : Pt) :=
  ∑ i ∈ P, max (deficit P (bucket P i p r) i B R q) 0

lemma err_int (m : ProbabilityMeasure Pt) (P : Finset Pt) (p : ℕ) (r : ℕ × ℕ) (B R : ℕ) :
    Integrable (err P p r B R) (m : Measure Pt) :=
  integrable_finsetSum _ fun _ _ => (deficit_int _ _ _ _ _ _).sup (integrable_const (0:ℝ))

lemma err_bound (hm : (m : Measure Pt) = centers Q) (hv : 0 < volume Q)
    (hs : ∀ x ∈ P, x ∈ square)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P Del)
    (hn : 0 < P.card) (hr : 0 < R) (p r) :
    (∫ q, err P p r B R q / (R:ℝ)^2 ∂(m : Measure Pt)) ≤
      Manuscript.factor Q 0 B Δ * (1/(P.card:ℝ) + 2 * Real.sqrt 2 / R) := by
  rw [integral_div,← cost_simplify Q 0 B Δ hn hr]
  simp only [Nat.cast_zero,zero_add,mul_one]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold err
  have hi (i) : Integrable (fun q => max (deficit P (bucket P i p r) i B R q) 0) (m : Measure Pt) :=
    (deficit_int m P (bucket P i p r) i B R).sup (integrable_const (0:ℝ))
  rw [integral_finsetSum _ fun i _ => hi i,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => anchor hm hv hs hB hb ha hi (bucket_closed _ _ _ _)
    (fun j hj => (mem_filter.mp (mem_filter.mp hj).1).2) hr

def sandwich (p : ℕ) (r : ℕ × ℕ) (f g : C(Ends,ℝ)) :=
  ∀ z, f z ≤ (rankBox p r).indicator (fun _ => (1:ℝ)) (xy z) ∧
    (rankBox p r).indicator (fun _ => (1:ℝ)) (xy z) ≤ g z

def probe (f g : C(Ends,ℝ)) (B : ℕ) := allTest f - paid g B 0

lemma sample_bound (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ x ∈ P, x ∈ square)
    (hf : sandwich p r f g) (hr : 0 < R) (B : ℕ)
    (Del : SimpleGraph Pt) (v : Pt → Pt) (q : Pt) :
    max (deficitAt (probe f g B) hr (raw P Del v q)) 0 ≤ err P p r B R q / (R:ℝ)^2 := by
  refine max_le ?_ (div_nonneg (sum_nonneg fun i _ => le_max_right _ _) (sq_nonneg _))
  rw [deficitAt,evaluate_eq _ (valid_raw _ _ _ _),physical_sum hs _ _ _
    (spatialTest _ hr).cont (spatialTest _ hr).compact]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [sum_pairs]
  refine sum_le_sum fun i hi => le_trans ?_ (le_max_left (deficit P (bucket P i p r) i B R q) 0)
  unfold deficit
  dsimp only
  rw [bucket,sum_filter,sum_filter,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro j hj
  have hj' := (mem_filter.mp hj).1
  have hl : (i,j) ∈ pairs P := mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj'⟩,(mem_filter.mp hj).2⟩
  have he : xy (abscissas (i,j)) = (X P i,X P j) := by
    simp [xy,abscissas,unitCoord,X_true hx,clip_eq (hs i hi).1,clip_eq (hs j hj').1]
  have hu := hf (abscissas (i,j))
  rw [he] at hu
  let W := Manuscript.weight P.card R (Second.origin P i j) q
  have hw : 0 ≤ W := tent_nn _
  simp only [spatialTest,Function.comp_apply,Manuscript.joint,shrink,probe,
    ContinuousMap.sub_apply,hidden_paid v q g B 0 hl,owed,add_zero]
  change W * (f (abscissas (i,j)) - B * (if ¬ Visible P i j then g (abscissas (i,j)) else 0)) ≤ _
  let b := (rankBox p r).indicator (fun _ => (1:ℝ)) (X P i,X P j)
  have hh : (if ¬ Visible P i j then b else 0) ≤
      (if ¬ Visible P i j then g (abscissas (i,j)) else 0) :=
    by split <;> first | exact hu.2 | exact le_rfl
  apply le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub hu.1 (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg B))) hw)
  by_cases h : (X P i,X P j) ∈ rankBox p r <;> by_cases h' : Visible P i j <;>
    simp [h,h',b,W]; ring_nf; exact le_rfl

end
end BLBC.Sweep.Local.Paper
