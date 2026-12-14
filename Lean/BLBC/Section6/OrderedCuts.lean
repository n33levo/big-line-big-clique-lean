import BLBC.Section6.Comparison

/-!
# Ordered cuts on one subsequence of the original configurations
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset
noncomputable section

abbrev Param := ℚ × ℚ
abbrev CutFamily := ℕ → Param → Pt

def move (P : Measure Pt) (x z y : ℝ) (k : Param) :=
  cutDirection (direction P x) (direction P z) (direction P y) k.1 k.2

def Respects (A : ℕ → Finset Pt) (l : CutFamily) (P : Measure Pt) (x z y : ℝ) : Prop :=
  ∀ r, Typical P r → ∀ a b, dot (direction P r) (move P x z y a) <
    dot (direction P r) (move P x z y b) → HigherNear A (fun j => l j a) (fun j => l j b) r

def CutLimits (A : ℕ → Finset Pt) (l : CutFamily) (ε : ℕ → ℝ)
    (P : Measure Pt) (x z y : ℝ) : Prop :=
  ∀ i a b, Tendsto (fun j => changeCount (A j) (l j a) (l j b) (probe i) (ε j)) atTop
    (𝓝 (dot (vectorIntegral (derivative P) (probe i)) (move P x z y b - move P x z y a)))

theorem ordered_cuts {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedAdmissible L t Δ) :
    ∃ (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (w : ℕ → Pt → Pt)
      (P : Measure Pt) (x z y : ℝ) (ε : ℕ → ℝ) (l : CutFamily),
      (∀ n, Admissible L t Δ (A n) (D n)) ∧
      (∀ n, IsMotion (A n) (w n) ∧ ¬ IsProjectiveOn (A n) (w n)) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      IsFiniteMeasure P ∧ NullSingletonClass (rho P) ∧ (∀ᵐ r ∂rho P, Typical P r) ∧
      ColumnRanks P x z y ∧ IsFiniteMeasure (diagonalLaw P x z y) ∧
      diagonalLaw P x z y ≠ 0 ∧
      NullSingletonClass ((diagonalLaw P x z y).map (horizontal P x z y)) ∧
      Tendsto ε atTop (𝓝[>] 0) ∧ Tendsto (fun j => (A j).card * ε j) atTop atTop ∧
      (∀ j k, avoids (A j) (l j k)) ∧ CutLimits A l ε P x z y ∧ Respects A l P x z y := by
  obtain ⟨A,D,w,F,q,P,x,z,y,ha,hw,hn,hl,hq,hp',hρ,hd,ht,hc,hf,hne,_,hξ⟩ :=
    select_typical_columns hp hu probe probeK (fun i => (probe_lip i).lipschitzOnWith)
  obtain ⟨ε,φ,l,hφ,hε,hs,hav,hg⟩ := witness_sequence hn (fun n => (ha n).1) hq
    (move P x z y) probe F hl (fun i => (hd i).1)
  have hlim : CutLimits (A ∘ φ) l ε P x z y := by
    intro i a b
    rw [← (hd i).2]
    exact hg i a b
  refine ⟨A ∘ φ,D ∘ φ,w ∘ φ,P,x,z,y,ε,l,fun n => ha _,fun n => hw _,hn.comp hφ.tendsto_atTop,
    hp',hρ,ht,hc,hf,hne,hξ,hε,hs,hav,hlim,?_⟩
  intro r hr a b h
  apply compare_near hr _ hs (fun i => hlim i a b)
  simp only [dot,Prod.fst_sub,Prod.snd_sub] at h ⊢
  linarith only [h]

end
end BLBC.Sweep
