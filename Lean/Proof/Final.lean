import Proof.Assembly
import Submission.PageOne

/-! §§12–14 and the deduction of §1. Equation (12.1) comes before the
measurable coefficient choice and the point mass argument. -/
namespace BLBC.AsWritten
open MeasureTheory ProbabilityTheory Filter Topology Set Classical Matrix
open Sweep Sweep.Second Sweep.Layers Sweep.Fields
open BLBC.Manuscript (Eq121)
noncomputable section
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 3000

/- Page 3. Count the surviving neighbours in the graph on P itself.
Every ray supplies a visible point. Deleted neighbours cost at most Δ. -/
theorem surviving_degree {P : Finset Pt} {L Δ : ℕ} (hl : 2 ≤ L)
    (hL : LineBound P L) (D : SimpleGraph P) (p : P) (hd : D.degree p ≤ Δ) :
    ((P.card : ℝ) - 1) / ((L : ℝ) - 1) - Δ ≤ ((Printed.graph P \ D).degree p : ℝ) := by
  obtain ⟨V,hV,hvis,hsize⟩ := exists_visible_partners hL p.property
  let G := Printed.graph P \ D
  have hs : V ⊆ P := hV.trans (Finset.erase_subset p.val P)
  have hsub : V.subtype (· ∈ P) ⊆ G.neighborFinset p ∪ D.neighborFinset p := by
    intro y hy
    have hv := Finset.mem_subtype.mp hy
    by_cases h : D.Adj p y
    · exact Finset.mem_union.mpr (.inr ((D.mem_neighborFinset p y).mpr h))
    have hne : p ≠ y := fun e => (Finset.mem_erase.mp (hV hv)).1
      (congrArg Subtype.val e.symm)
    exact Finset.mem_union.mpr (.inl ((G.mem_neighborFinset p y).mpr
      ((SimpleGraph.sdiff_adj _ _ _ _).mpr ⟨⟨hne,hvis y.val hv⟩,h⟩)))
  have hv : V.card ≤ G.degree p + Δ := by
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_subtype,Finset.filter_true_of_mem (fun _ h => hs h),
      G.card_neighborFinset_eq_degree,D.card_neighborFinset_eq_degree] at hc
    exact hc.trans (Nat.add_le_add_left hd _)
  have he := hsize.trans (Nat.mul_le_mul_left (L-1) hv)
  rw [Finset.card_erase_of_mem p.property] at he
  have hn : P.card ≤ (L-1)*(G.degree p + Δ) + 1 := by omega
  have hr : (P.card:ℝ) ≤ ((L-1:ℕ):ℝ) * ((G.degree p:ℝ) + Δ) + 1 := by exact_mod_cast hn
  rw [Nat.cast_sub (by omega : 1 ≤ L),Nat.cast_one] at hr
  have hl' : (2:ℝ) ≤ L := by exact_mod_cast hl
  change _ ≤ (G.degree p:ℝ)
  rw [sub_le_iff_le_add,div_le_iff₀ (by linarith : 0 < (L:ℝ)-1)]
  linarith

theorem positive_degree {P : Finset Pt} {L Δ : ℕ} (hl : 2 ≤ L)
    (hL : LineBound P L) (D : SimpleGraph P) (p : P) (hd : D.degree p ≤ Δ)
    (hn : (L - 1) * Δ + 2 ≤ P.card) :
    0 < ((P.card : ℝ) - 1) / ((L : ℝ) - 1) - Δ ∧
    ((P.card : ℝ) - 1) / ((L : ℝ) - 1) - Δ ≤ ((Printed.graph P \ D).degree p : ℝ) := by
  refine ⟨?_,surviving_degree hl hL D p hd⟩
  have hr : ((L-1:ℕ):ℝ) * Δ + 2 ≤ (P.card:ℝ) := by exact_mod_cast hn
  rw [Nat.cast_sub (by omega : 1 ≤ L),Nat.cast_one] at hr
  have hl' : (2:ℝ) ≤ L := by exact_mod_cast hl
  rw [sub_pos,lt_div_iff₀ (by linarith : 0 < (L:ℝ)-1)]
  linarith

theorem two : Pred 2 := by
  intro L Δ
  by_cases hsmall : L ≤ 1
  · exact ⟨2, thmBound_of_lineBound_le_one hsmall⟩
  refine ⟨(L-1)*Δ + 2, ?_⟩
  intro P Del hn hL hd
  obtain ⟨x,hx⟩ : P.Nonempty := Finset.card_pos.mp (by omega)
  let p : P := ⟨x,hx⟩
  let e : P ↪ Pt := ⟨Subtype.val,Subtype.val_injective⟩
  let D := Del.comap e
  have hdeg : D.degree p ≤ Δ := by
    have h := hd p.val p.property ((D.neighborFinset p).map e)
    rw [← D.card_neighborFinset_eq_degree,← Finset.card_map (f := e)]
    apply h
    · intro y hy
      obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
      exact z.property
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      exact (D.mem_neighborFinset p z).mp hz
  obtain ⟨h₁,h₂⟩ := positive_degree (by omega) hL D p hdeg hn
  let G := Printed.graph P \ D
  have hpos : 0 < G.degree p := by exact_mod_cast h₁.trans_le h₂
  rw [← G.card_neighborFinset_eq_degree] at hpos
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hpos
  obtain ⟨⟨hpq,hv⟩,hdel⟩ := (SimpleGraph.sdiff_adj _ _ _ _).mp
    ((G.mem_neighborFinset p q).mp hq)
  have hne : p.val ≠ q.val := fun h => hpq (Subtype.ext h)
  refine ⟨insert p.val {q.val}, ?_, ?_⟩
  · refine (isSurvivingClique_singleton Del q.property).insert p.property ?_
    intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact ⟨hv,hdel⟩
  · rw [Finset.card_insert_of_notMem (by simpa using hne),Finset.card_singleton]

/-- Choose the least failed clique size over all L and Δ, before fixing
the parameters of a counterexample. Its predecessor satisfies (2.1). -/
theorem first_failure (h : ¬ (∀ k, Pred k)) :
    ∃ t L Δ, 2 ≤ t ∧ 2 ≤ L ∧ Pred t ∧ UnboundedAdmissible L t Δ := by
  have he : ∃ k, ¬ Pred k := not_forall.mp h
  have hf : ¬ Pred (Nat.find he) := Nat.find_spec he
  cases heq : Nat.find he with
  | zero =>
    rw [heq] at hf
    exact (hf pred_zero).elim
  | succ t =>
    have hp : Pred t := by
      by_contra hb
      have hmin := Nat.find_min' he hb
      omega
    rw [heq] at hf
    have ht : 2 ≤ t := by
      by_contra! hlt
      interval_cases t
      · exact hf pred_one
      · exact hf two
    unfold Pred at hf
    push Not at hf
    obtain ⟨L,Δ,hfail⟩ := hf
    have hl : 2 ≤ L := by
      by_contra! hlt
      exact hfail 2 (thmBound_of_lineBound_le_one (by omega))
    refine ⟨t,L,Δ,ht,hl,hp,?_⟩
    intro N
    have hN := hfail N
    unfold ThmBound at hN
    push Not at hN
    obtain ⟨P,D,hn,hL,hd,hno⟩ := hN
    exact ⟨P,D,⟨hL,hd,hno⟩,hn⟩

theorem proposition_12_1 {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedNonrigid L t Δ) :
    ∃ (ξ : Measure ℝ) (κ : VelocityKernel),
      IsProbabilityMeasure ξ ∧ NullSingletonClass ξ ∧ (∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) ∧
      IsMarkovKernel κ ∧ Eq121 ξ κ ∧
      ∀ M, ¬ (∀ᵐ z ∂(ξ.prod unitVolume) ⊗ₘ κ, z.2 = asField M z.1) := by
  exact Submitted.BLBC.Sweep.Layers.AsWritten.proposition_12_1 hp hu

theorem final_contradiction {t L Δ : ℕ} (hp : Pred t) (hu : UnboundedNonrigid L t Δ) : False := by
  obtain ⟨ξ,κ,hξ,hd,hx,hκ,he,hno⟩ := proposition_12_1 hp hu
  obtain ⟨w,hw,_,h,heq⟩ := lemma_14_1 hx he
  obtain ⟨u,v,a,b,c,d,r,s,hF⟩ := BLBC.AsWritten.proposition_14_3 hx hw heq
  let M : Mat := !![a,b,u; c,d,v; -r,-s,0]
  apply hno M
  have hfst : ((ξ.prod unitVolume) ⊗ₘ κ).map Prod.fst = ξ.prod unitVolume :=
    Measure.fst_compProd _ _
  change ∀ᵐ z ∂ξ.prod unitVolume, w z = _ at hF
  rw [← hfst] at hF
  filter_upwards [h,ae_of_ae_map measurable_fst.aemeasurable hF] with z hz hfield
  rw [hz,hfield]
  change projField _ _ _ _ _ _ _ _ z.1 = affineVelocity z.1 (M *ᵥ hom z.1)
  ext <;> simp [M,affineVelocity,projField,hom,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem theorem_1_1 : MainTheorem := by
  suffices h : ∀ k, Pred k from fun L k Δ => h k L Δ
  by_contra hf
  obtain ⟨t,L,Δ,_,_,hp,hu⟩ := first_failure hf
  exact final_contradiction hp (Submitted.BLBC.submitted_lemma_3_3 t L Δ hu)

theorem page_1 : Printed.Theorem11 := Submission.page_one_of_main theorem_1_1
theorem corollary_1_2 : BigLineBigCliqueConjecture := conjecture_of_mainTheorem theorem_1_1

theorem finite_N : Printed.Corollary12 := by
  intro ℓ k hℓ hk
  obtain ⟨n,hn⟩ := corollary_1_2 ℓ k hℓ hk
  have hu : Printed.N ℓ k ≤ n := sInf_le ⟨n,hn,rfl⟩
  exact hu.trans_lt (ENat.natCast_lt_top _)

theorem green_70 : Green70Statement := conjecture_iff_green70.mp corollary_1_2

theorem mainTheorem_verified : MainTheorem := theorem_1_1
theorem blbc_verified : BigLineBigCliqueConjecture := corollary_1_2
theorem green70_verified : Green70Statement := green_70

end
end BLBC.AsWritten

namespace Printed
open Classical
noncomputable section

/-- The infimum in the definition of N is attained by a natural number. -/
theorem least_threshold (ℓ k : ℕ) (hℓ : 2 ≤ ℓ) (hk : 2 ≤ k) :
    ∃ n : ℕ, IsLeast {m | Works ℓ k m} n ∧ N ℓ k = n := by
  have h : ∃ n, Works ℓ k n := BLBC.AsWritten.corollary_1_2 ℓ k hℓ hk
  let n := Nat.find h
  have hn : Works ℓ k n := Nat.find_spec h
  have hmin : ∀ m, Works ℓ k m → n ≤ m := fun _ hm => Nat.find_min' h hm
  refine ⟨n,⟨hn,fun {m} hm => hmin m hm⟩,?_⟩
  unfold N
  refine le_antisymm (sInf_le ⟨n,hn,rfl⟩) (le_sInf ?_)
  rintro _ ⟨m,hm,rfl⟩
  change (n:ℕ∞) ≤ (m:ℕ∞)
  exact_mod_cast hmin m hm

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
