import BLBC.Section8.Deficit

/-!
# The positive deficit in a square is bounded by the band charges
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


def bill (P : Finset Pt) (K p R B Δ : ℕ) (q : Pt) :=
  ∑ i ∈ P, ∑ r ∈ tags (divisions P K) p, charge P K p R B Δ i r q

def deficit (K R B : ℕ) (ε : ℝ) (f : C(Ends,ℝ)) (ω : Process) :=
  max (readBlock K R (allTest f) ω - readBlock 0 (R+2*K) (paid f B ε) ω) 0

variable {P : Finset Pt} {D : SimpleGraph Pt} {L t Δ B p K : ℕ}
  {ε : ℝ} {f : C(Ends,ℝ)} {π : ProbabilityMeasure Process}

lemma deficit_meas (K R B : ℕ) (ε : ℝ) (f : C(Ends,ℝ)) : Measurable (deficit K R B ε f) :=
  ((readBlock_meas _ _ _).sub (readBlock_meas _ _ _)).max measurable_const

lemma deficit_cont {ω : Process} (hw : validLists ω)
    (K R B : ℕ) (ε : ℝ) (f : C(Ends,ℝ)) : ContinuousAt (deficit K R B ε f) ω := by
  have hv : finiteLists ω := fun h => ⟨size ω h,mt (hw h _).mp (lt_irrefl _)⟩
  exact ((readBlock_cont hv _ _ _).sub (readBlock_cont hv _ _ _)).max continuousAt_const

lemma deficit_int [IsFiniteMeasure (average π)]
    (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))
    (K R B : ℕ) (ε : ℝ) (f : C(Ends,ℝ)) : Integrable (deficit K R B ε f) (π : Measure Process) :=
  ((readBlock_int ht K R (allTest f)).sub (readBlock_int ht 0 (R+2*K) (paid f B ε))).pos_part

theorem deficit_le (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ x ∈ P, x ∈ square)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P D)
    (hp : 0 < p) (hK : 0 < K) (he : 0 ≤ ε)
    (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ 1) (ho : oscillates f p ε)
    (v : Pt → Pt) (R : ℕ) (q : Pt) :
    deficit K R B ε f (raw P D v q) ≤ bill P K p R B Δ q := by
  let a := fun l : Index => (region K R).indicator
    (fun _ => f (abscissas l)) (site P q l)
  let b := fun l : Index => (region 0 (R+2*K)).indicator
    (fun _ => owed P f B ε l) (site P q l)
  have heq : readBlock 0 (R+2*K) (paid f B ε) (raw P D v q) = ∑ l ∈ pairs P, b l := by
    rw [readBlock_raw hs]
    refine sum_congr rfl fun l hl => ?_
    rw [hidden_paid v q f B ε hl]
  rw [deficit,heq,readBlock_raw hs,max_le_iff,sub_le_iff_le_add',bill]
  constructor
  · change (∑ l ∈ pairs P, a l) ≤ (∑ l ∈ pairs P, b l) + _
    rw [sum_pairs P a,sum_pairs P b,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_bands hx hs i (divisions P K) p (fun j => a (i,j)),
        ← sum_bands hx hs i (divisions P K) p (fun j => b (i,j)),← sum_add_distrib]
    exact sum_le_sum fun r _ => band_deficit hx hs hB hb ha hi hp hK he hf hf' ho r R q
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      Set.indicator_nonneg (fun _ _ => by positivity) _

end
end BLBC.Sweep.Local

