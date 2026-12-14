import BLBC.Section6.Retain
import BLBC.Extend

/-!
# The selected labels form a large convex restriction

The constraints on ranks are represented by open affine inequalities
against all excluded labels on either side. This works for empty sets too.
-/
namespace BLBC.Sweep
open Finset Set
noncomputable section

def rankSlab (A : Finset Pt) (a b : ℝ) : Set Pt :=
  {p | (∀ q ∈ A, R A q < a → X A q < X A p) ∧ (∀ q ∈ A, b < R A q → X A p < X A q)}

lemma rankSlab_iff {A : Finset Pt} {p : Pt} (hp : p ∈ A) (a b : ℝ) :
    p ∈ rankSlab A a b ↔ R A p ∈ Icc a b := by
  constructor
  · intro h
    exact ⟨le_of_not_gt fun hr => lt_irrefl _ (h.1 p hp hr),
      le_of_not_gt fun hr => lt_irrefl _ (h.2 p hp hr)⟩
  · intro h
    exact ⟨fun q hq hr => (R_strict_iff hq hp).mp (hr.trans_le h.1),
      fun q hq hr => (R_strict_iff hp hq).mp (h.2.trans_lt hr)⟩

lemma rankSlab_convex (A : Finset Pt) (a b : ℝ) : Convex ℝ (rankSlab A a b) := by
  rw [convex_iff_forall_pos]
  intro p hp q hq u v hu hv he
  constructor
  · intro r hr h
    rw [X_mix]
    exact comb_lt hu hv he (hp.1 r hr h) (hq.1 r hr h).le
  · intro r hr h
    rw [X_mix]
    have := comb_lt hu hv he (neg_lt_neg (hp.2 r hr h)) (neg_le_neg (hq.2 r hr h).le)
    linarith

lemma cutSlab_convex (A : Finset Pt) (l l' : Pt) :
    Convex ℝ {p : Pt | lineHeight l (X A p) ≤ p.2 ∧ p.2 < lineHeight l' (X A p)} := by
  rw [convex_iff_forall_pos]
  intro p hp q hq u v hu hv he
  have h₁ := comb_le hu hv he (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hq.1)
  have h₂ := comb_lt hu hv he (sub_pos.mpr hp.2) (sub_nonneg.mpr hq.2.le)
  simp only [mem_ofPred_eq,X_mix,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  unfold lineHeight at *
  constructor
  · linarith only [h₁,congrArg (fun t => l.2 * t) he]
  · linarith only [h₂,congrArg (fun t => l'.2 * t) he]

theorem convex_retain (A : Finset Pt) (l : Param → Pt) (a b : ℝ) :
    ConvexRestriction A (retain A l (Icc a b)) := by
  refine ⟨fun _ hp => (mem_band.mp hp).1,_,(rankSlab_convex A a b).inter
    (cutSlab_convex A (l (level 0)) (l (level 1))),fun p hp => ?_⟩
  simp only [retain,mem_band,hp,true_and,mem_inter_iff,rankSlab_iff hp,mem_ofPred_eq]

theorem restriction {L t Δ B : ℕ} (hB : ThmBound L t Δ B) (hB' : 0 < B)
    {A Q : Finset Pt} {D : SimpleGraph Pt} {w : Pt → Pt}
    (ha : Admissible L t Δ A D) (hw : IsMotion A w ∧ ¬ IsProjectiveOn A w)
    (hQ : ConvexRestriction A Q) (hn : B * (Δ + L + 1) ≤ Q.card) :
    Admissible L t Δ Q D ∧ IsMotion Q w ∧ ¬ IsProjectiveOn Q w := by
  refine ⟨⟨ha.1.mono hQ.1,ha.2.1.mono hQ.1,?_⟩,
    fun i hi j hj k hk => hw.1 i (hQ.1 hi) j (hQ.1 hj) k (hQ.1 hk),
    fun h => hw.2 (extend hB hB' ha hQ hn hw.1 h)⟩
  rintro ⟨S,hS,he⟩
  exact ha.2.2 ⟨S,hS.of_blockerClosed hQ.blockerClosed,he⟩

end
end BLBC.Sweep
