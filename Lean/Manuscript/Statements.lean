import Manuscript.Targets
import Manuscript.Assemble

/-! Compare independently elaborated statements with the closed proofs
in the new assembly. This includes the least integer in Corollary 1.2. -/
namespace Printed
open Classical
noncomputable section

theorem graph_eq (P : Finset Point) : graph P = BLBC.Submission.visibilityGraph P := rfl
theorem theorem_eq : Theorem11 = BLBC.Submission.PageOne := rfl
theorem theorem_1_1 : Theorem11 := BLBC.Manuscript.page_one

theorem strengthened : VerificationTargets.Strengthened :=
  BLBC.mainTheorem_iff_unfolded.mp BLBC.Manuscript.mainTheorem_verified
theorem conjecture : VerificationTargets.Conjecture := BLBC.Manuscript.blbc_verified
theorem green70 : VerificationTargets.Green70 := BLBC.Manuscript.green70_verified

theorem least_threshold (ℓ k : ℕ) (hℓ : 2 ≤ ℓ) (hk : 2 ≤ k) :
    ∃ n : ℕ, IsLeast {m | Works ℓ k m} n ∧ N ℓ k = n := by
  have h : ∃ n, Works ℓ k n := conjecture ℓ k hℓ hk
  let n := Nat.find h
  have hn : Works ℓ k n := Nat.find_spec h
  have hmin : ∀ m, Works ℓ k m → n ≤ m := fun _ hm => Nat.find_min' h hm
  refine ⟨n,⟨hn,fun {m} hm => hmin m hm⟩,?_⟩
  unfold N
  refine le_antisymm (sInf_le ⟨n,hn,rfl⟩) (le_sInf ?_)
  rintro _ ⟨m,hm,rfl⟩
  change (n:ℕ∞) ≤ (m:ℕ∞)
  exact_mod_cast hmin m hm

theorem corollary_1_2 : Corollary12 := by
  intro ℓ k hℓ hk
  obtain ⟨n,_,hn⟩ := least_threshold ℓ k hℓ hk
  rw [hn]
  exact ENat.natCast_lt_top _

theorem infinity_iff (ℓ k : ℕ) : N ℓ k = ⊤ ↔ ¬∃ n, Works ℓ k n := by
  constructor
  · rintro h ⟨n,hn⟩
    have hu : N ℓ k ≤ n := sInf_le ⟨n,hn,rfl⟩
    exact (hu.trans_lt (ENat.natCast_lt_top _)).ne h
  · intro h
    have he : {n | Works ℓ k n} = ∅ := Set.eq_empty_of_forall_notMem fun n hn => h ⟨n,hn⟩
    simp [N,he]

end
end Printed

#print Printed.Theorem11
#print Printed.Works
#print Printed.N
#print Printed.Corollary12
#print axioms Printed.theorem_1_1
#print axioms Printed.least_threshold
#print axioms Printed.corollary_1_2
#print axioms Printed.strengthened
#print axioms Printed.conjecture
#print axioms Printed.green70
#print axioms Matched.BLBC.Submission.lemma_6_2
#print axioms Matched.BLBC.Submission.lemma_14_2
#print axioms Matched.BLBC.Submission.proposition_14_3

