import BLBC.Section8.CarrierLimit

/-!
# The ordinal comparison at three fixed physical abscissas

The same sequence of lines is used at every typical position.
The choice of the sequence requires only countably many probes
and rational displacement parameters.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


def comparesAt (l : CutFamily) (P : Measure Pt) (x z y : ℝ) :=
  ∀ r, Typical P r → ∀ a b,
    dot (direction P r) (Sweep.move P x z y a) < dot (direction P r) (Sweep.move P x z y b) →
    ∀ᶠ n in atTop, lineHeight (l n a) r < lineHeight (l n b) r

def fixedStage (l : CutFamily) (x z y : ℝ) (n : ℕ) : Stage := ⟨x,z,y,l n⟩

variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {ω : Process} {Q : Set Pt} {δ : ℝ} {G : Test → Pt}
  {φ : ℕ → ℕ} {q : ℕ → Pt} {L : ℕ} {P : Measure Pt} {x z y : ℝ}


theorem fixed_ordinal {l : CutFamily} (hc : ColumnRanks P x z y) (ho : comparesAt l P x z y) :
    (∀ᶠ n in atTop, (fixedStage l x z y n).Valid) ∧ OrdinalLimits (fixedStage l x z y) := by
  let S := fixedStage l x z y
  have h₁ : Compares S Stage.a Prod.fst :=
    fun a b h => ho x hc.2.1 a b (hc.left h)
  have h₂ : Compares S Stage.b (fun a => a.1+a.2) :=
    fun a b h => ho z hc.2.2.1 a b (hc.middle h)
  have h₃ : Compares S Stage.c Prod.snd :=
    fun a b h => ho y hc.2.2.2.1 a b (hc.right h)
  have hv : ∀ᶠ n in atTop, (S n).Valid :=
    (h₂ 0 1 (by norm_num)).mono fun _ h => ⟨hc.1.2.1,hc.1.2.2.1,sub_pos.mpr h⟩
  exact ⟨hv,apply_ordinal hv h₁ h₂ h₃⟩

end
end BLBC.Sweep.Local
