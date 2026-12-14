import BLBC.Section7.Partners

/-!
# Double counting the high-velocity anchors

At fixed partner j the admissible blockers all lie in a horizontal
strip through j. A blocker can account for at most L anchors. Thus
a second use of the strip bound replaces the near-diagonal product
estimate.
-/
namespace BLBC.Sweep
open Finset Classical
noncomputable section

def fast (P : Finset Pt) (w : Pt → Pt) (K : ℝ) := P.filter fun i => K < ‖w i‖

variable {P S : Finset Pt} {j : Pt} {L t Δ B C : ℕ} {γ δ : ℝ}

lemma count_at_partner (hl : LineBound P L) (hq : ∀ p ∈ P, p ∈ square) (hS : S ⊆ P) :
    (S.filter fun i => hasNear P γ i j).card ≤ L * (narrow P j (1,0) γ).card := by
  let H := S.filter fun i => hasNear P γ i j
  have hsub : H ⊆ P.erase j := by
    intro i hi
    obtain ⟨hi',hne,_⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨hne,hS hi'⟩
  have hex : ∀ i ∈ H, ∃ s ∈ P, s ∈ openSegment ℝ i j ∧ |s.2-j.2| ≤ γ :=
    fun i hi => (mem_filter.mp hi).2.2
  choose! s hs h using hex
  have hseg : ∀ i ∈ H, s i ∈ openSegment ℝ j i :=
    fun i hi => by rw [openSegment_symm]; exact (h i hi).1
  have hm : H.filter (fun i => s i ∈ narrow P j (1,0) γ) = H := by
    apply filter_true_of_mem
    intro i hi
    refine mem_filter.mpr ⟨hs i hi,hq _ (hs i hi),?_⟩
    simpa [det2] using (h i hi).2
  exact (show H.card ≤ _ from hm ▸ bad_blockers (Z := narrow P j (1,0) γ) hl hsub hseg)

lemma count_swap (S P : Finset Pt) (γ : ℝ) :
    (∑ i ∈ S, (nearPartners P γ i).card) =
    ∑ j ∈ P, (S.filter fun i => hasNear P γ i j).card := by
  simp only [nearPartners,Finset.card_filter]
  exact sum_comm

theorem fast_card {D : SimpleGraph Pt} {w : Pt → Pt}
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P D)
    (hn : 8*(B*(2*Δ+2)+1) ≤ P.card) (hq : ∀ p ∈ P, p ∈ square)
    (hw : IsMotion P w) (hquant : Quantile P w (cutoff B L P.card))
    (hd : 0 < δ) (hg : 0 < γ)
    (hs : ∀ i ∈ P, ∀ v : Pt, ‖v‖ = 1 → 4*B*(narrow P i v δ).card ≤ P.card)
    (hu : ∀ j ∈ P, C*(2*B*L)*(narrow P j (1,0) γ).card ≤ P.card) :
    C * (fast P w (4/(γ*δ))).card ≤ P.card := by
  let S := fast P w (4/(γ*δ))
  have hsub : S ⊆ P := filter_subset _ _
  have hlow : S.card * P.card ≤ 2*B * ∑ i ∈ S, (nearPartners P γ i).card := by
    rw [mul_sum,← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨hi',hbig⟩ := mem_filter.mp hi
    exact many_partners hB hb ha hn hq hw hquant hd hg hi' hbig
      (hs i hi' _ (unitV_norm (lt_trans (by positivity) hbig)))
  have hpos : 0 < P.card := lt_of_lt_of_le (by positivity) hn
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left C hlow).trans
  rw [count_swap,mul_sum,mul_sum,← Nat.nsmul_eq_mul P.card P.card,← sum_const]
  apply sum_le_sum
  intro j hj
  have h := count_at_partner (j := j) (γ := γ) ha.1 hq hsub
  apply (Nat.mul_le_mul_left C (Nat.mul_le_mul_left (2*B) h)).trans
  simpa only [mul_assoc] using hu j hj

end
end BLBC.Sweep
