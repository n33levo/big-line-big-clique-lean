import Manuscript.Quantiles
import BLBC.Section7.Tail

/-! §8.2. Count actual ordered blocker and partner pairs in a closed
distance neighbourhood. The plane carries Lean's product norm. -/
namespace BLBC.Sweep.Manuscript
open Finset Classical
noncomputable section
set_option maxHeartbeats 600000

def close (P : Finset Pt) (γ : ℝ) (j : Pt) := P.filter fun s => dist s j ≤ γ
def hasClose (P : Finset Pt) (γ : ℝ) (i j : Pt) : Prop :=
  i ≠ j ∧ ∃ s ∈ P, s ∈ openSegment ℝ i j ∧ dist s j ≤ γ
def partners (P : Finset Pt) (γ : ℝ) (i : Pt) := P.filter (hasClose P γ i)

variable {P S : Finset Pt} {i j s : Pt} {L t Δ B : ℕ} {γ δ : ℝ} {w : Pt → Pt}


lemma partner_arith {n m g z u : ℕ} (hb : 0 < B) (hn : 8*(B*(2*Δ+2)+1) ≤ n)
    (hm : (n-1)/B ≤ m + 2*Δ + 1) (hl : m ≤ g + z + L*z + u)
    (hz : 100*(B*((L+1)*z)) ≤ n) (hu : 4*B*u ≤ n) : n ≤ 2*B*g := by
  have h₁ : n-1 < (m+2*Δ+1+1)*B := (Nat.div_lt_iff_lt_mul hb).mp (by omega)
  have h₂ : n ≤ B*g + B*((L+1)*z) + B*u + B*(2*Δ+2) + 1 := by
    have h₃ : n ≤ (m+2*Δ+1+1)*B+1 := by omega
    refine h₃.trans ?_
    calc
      _ ≤ (g + z + L*z + u+2*Δ+1+1)*B+1 := by gcongr
      _ = _ := by ring
  rw [mul_assoc] at hu ⊢
  omega


end
end BLBC.Sweep.Manuscript
