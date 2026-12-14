import Manuscript.Specialize

/-! The free order on the chosen basis. Multiplication uses exactly the
finitely many structure constants whose denominators have been inverted. -/
namespace BLBC.Manuscript.Reduction
open Classical Module
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2400

variable {K E ι : Type} [Field K] [Field E] [Algebra K E] [Fintype ι]
  (b : Basis ι K E) (R : Subring K) (i₀ : ι) (hone : b i₀ = 1)
  (hm : ∀ i j k, b.repr (b i * b j) k ∈ R)

lemma product (x y : E) (k : ι) :
    b.repr (x*y) k = ∑ i, ∑ j, b.repr x i * (b.repr y j * b.repr (b i*b j) k) := by
  calc
    _ = b.repr ((∑ i, b.repr x i • b i) * (∑ j, b.repr y j • b j)) k := by
      rw [b.sum_repr,b.sum_repr]
    _ = _ := by
      simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
        map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]

      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype ι] in
lemma basis_mem (i k : ι) : b.repr (b i) k ∈ R := by
  rw [b.repr_self,Finsupp.single_apply]
  split
  · exact R.one_mem
  · exact R.zero_mem

def order (hone : b i₀ = 1) (hm : ∀ i j k, b.repr (b i*b j) k ∈ R) : Subring E where
  carrier := {x | ∀ k, b.repr x k ∈ R}
  one_mem' := by rw [← hone]; exact basis_mem b R i₀
  zero_mem' := by intro k; simp
  add_mem' := by
    intro x y hx hy k
    rw [map_add,Finsupp.add_apply]
    exact R.add_mem (hx k) (hy k)
  neg_mem' := by
    intro x hx k
    rw [map_neg,Finsupp.neg_apply]
    exact R.neg_mem (hx k)
  mul_mem' := by
    intro x y hx hy k
    rw [product]
    exact R.sum_mem fun i _ => R.sum_mem fun j _ => R.mul_mem (hx i) (R.mul_mem (hy j) (hm i j k))

variable {b R i₀}
local notation "O" => order b R i₀ hone hm

def coordinate (x : O) (k : ι) : R := ⟨b.repr (x:E) k,x.property k⟩

lemma coord_add (x y : O) (k : ι) :
    coordinate hone hm (x+y) k = coordinate hone hm x k + coordinate hone hm y k := by
  apply Subtype.ext
  change b.repr ((x:E)+y) k = _
  rw [map_add,Finsupp.add_apply]
  rfl

lemma coord_sub (x y : O) (k : ι) :
    coordinate hone hm (x-y) k = coordinate hone hm x k - coordinate hone hm y k := by
  apply Subtype.ext
  change b.repr ((x:E)-y) k = _
  rw [map_sub,Finsupp.sub_apply]
  rfl

lemma coord_mul (x y : O) (k : ι) :
    coordinate hone hm (x*y) k = ∑ i, ∑ j, coordinate hone hm x i *
      (coordinate hone hm y j * (⟨_,hm i j k⟩ : R)) := by
  apply Subtype.ext
  change b.repr ((x:E)*y) k = _
  rw [product]
  simp [coordinate]

def reconstruct (c : ι → R) : O :=
  ⟨∑ i, (c i:K) • b i,by
    intro k
    simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    exact R.sum_mem fun i _ => R.mul_mem (c i).property (basis_mem b R i k)⟩

lemma coord_reconstruct (c : ι → R) (k : ι) :
    coordinate hone hm (reconstruct hone hm c) k = c k := by
  apply Subtype.ext
  change b.repr (∑ i, (c i:K) • b i) k = (c k:K)
  simp [Finsupp.finsetSum_apply,Finsupp.single_apply]

variable {p : ℕ} [Fact p.Prime]

def ideal (φ : R →+* ZMod p) : Ideal O where
  carrier := {x | ∀ i, φ (coordinate hone hm x i) = 0}
  zero_mem' := by
    intro i
    have e : coordinate hone hm 0 i = 0 := by apply Subtype.ext; simp [coordinate]
    rw [e,map_zero]
  add_mem' := by
    intro x y hx hy i
    rw [coord_add,map_add,hx i,hy i,zero_add]
  smul_mem' := by
    intro x y hy k
    change ∀ i, φ (coordinate hone hm y i) = 0 at hy
    rw [smul_eq_mul,coord_mul]
    simp only [map_sum,map_mul,hy,zero_mul,mul_zero,Finset.sum_const_zero]

end
end BLBC.Manuscript.Reduction
