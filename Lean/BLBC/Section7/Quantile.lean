import BLBC.Section7.Minimize

/-!
# The normalized motion and its two quantile bounds
-/
namespace BLBC.Sweep
open Finset Classical
noncomputable section

variable {P S : Finset Pt} {w : Pt → Pt} {L t Δ B k : ℕ} {D : SimpleGraph Pt}

def Quantile (P : Finset Pt) (w : Pt → Pt) (k : ℕ) : Prop :=
  k ≤ (P.filter fun p => ‖w p‖ ≤ 1).card ∧
  ∀ M, (P.filter fun p => ‖w p - asField M p‖ < 1).card < k

lemma motion_scale (hw : IsMotion P w) (a : ℝ) : IsMotion P (a • w) := by
  intro i hi j hj p hp u hu hv he
  have hh := hw i hi j hj p hp u hu hv he
  simp only [Pi.smul_apply,det2,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] at hh ⊢
  linear_combination a * hh


end
end BLBC.Sweep
