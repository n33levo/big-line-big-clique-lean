import Manuscript.Order

/-! The residue of the free order has exactly d independent coordinates
in the prime field. Take a maximal ideal only after this specialization. -/
namespace BLBC.Manuscript.Reduction
open Classical Module
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2400

variable {K E ι : Type} [Field K] [Field E] [Algebra K E] [Fintype ι]
  {b : Basis ι K E} {R : Subring K} {i₀ : ι} (hone : b i₀ = 1)
  (hm : ∀ i j k, b.repr (b i * b j) k ∈ R) {p : ℕ} [Fact p.Prime] (φ : R →+* ZMod p)

local notation "O" => order b R i₀ hone hm
local notation "J" => ideal hone hm φ

theorem residue_coordinates : Nonempty ((↥O ⧸ J) ≃+ (ι → ZMod p)) := by
  let q := Ideal.Quotient.mk J
  let v (x : O) (k : ι) := φ (coordinate hone hm x k)
  have eq (x y : O) : q x = q y ↔ v x = v y := by
    rw [Ideal.Quotient.eq,funext_iff]
    change (∀ k, φ (coordinate hone hm (x-y) k) = 0) ↔ _
    simp only [coord_sub,map_sub,sub_eq_zero,v]
  choose r hr using (Ideal.Quotient.mk_surjective (I := J))
  let F := v ∘ r
  have hF (x : O) : F (q x) = v x := (eq _ _).mp (hr _)
  have hin : Function.Injective F := by
    intro x y h
    exact (hr x).symm.trans (((eq _ _).mpr h).trans (hr y))
  have hsu : Function.Surjective F := by
    intro a
    choose c hc using fun i => mod_surj φ (a i)
    refine ⟨q (reconstruct hone hm c),?_⟩
    rw [hF]
    funext k
    simp [v,coord_reconstruct,hc]
  refine ⟨{ Equiv.ofBijective F ⟨hin,hsu⟩ with map_add' := ?_ }⟩
  intro x y
  change F (x+y) = F x + F y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I := J) x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective (I := J) y
  change F (q x + q y) = F (q x) + F (q y)
  rw [← map_add,hF,hF,hF]
  funext k
  simp [v,coord_add]

include φ in
theorem quotient_field :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nonempty (O →+* F) := by
  obtain ⟨e⟩ := residue_coordinates hone hm φ
  let : Nonempty ι := ⟨i₀⟩
  let : Finite (↥O ⧸ J) := Finite.of_injective e e.injective
  let : Nontrivial (↥O ⧸ J) := e.surjective.nontrivial
  obtain ⟨m,hm'⟩ := Ideal.exists_maximal (↥O ⧸ J)
  let := Ideal.Quotient.field m
  let : Finite ((↥O ⧸ J) ⧸ m) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  exact ⟨_, inferInstance, inferInstance,⟨(Ideal.Quotient.mk m).comp (Ideal.Quotient.mk J)⟩⟩

end
end BLBC.Manuscript.Reduction
