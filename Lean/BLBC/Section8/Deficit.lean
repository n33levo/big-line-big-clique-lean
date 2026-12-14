import BLBC.Section8.Blocks

/-!
# A finite local deficit estimate

A nonempty band is charged once at a representative chosen before
sampling the center. Whenever any partner lands in the inner square,
the representative and every hidden partner land in the outer square.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


abbrev Ends := UnitCoord × UnitCoord
def ends (z : Details) : Ends := (z.1.1,z.2.1.1)
def flags (z : Details) : Bool := z.2.2.1
def abscissas (i : Index) : Ends := (unitCoord i.1.1,unitCoord i.2.1)

lemma ends_cont : Continuous ends := by unfold ends; fun_prop
lemma flags_cont : Continuous flags := by unfold flags; fun_prop

def allTest (f : C(Ends,ℝ)) : C(Details,ℝ) := ⟨f ∘ ends,f.continuous.comp ends_cont⟩

def hiddenTest (f : C(Ends,ℝ)) : C(Details,ℝ) :=
  ⟨fun z => if flags z then f (ends z) else 0,by
    have h : IsClopen {z | flags z = true} :=
      ⟨(isClosed_discrete {true}).preimage flags_cont,(isOpen_discrete {true}).preimage flags_cont⟩
    convert h.continuous_indicator (f.continuous.comp ends_cont) using 1
    ext z
    simp [Set.indicator]⟩

def paid (f : C(Ends,ℝ)) (B : ℕ) (ε : ℝ) : C(Details,ℝ) :=
  (B:ℝ) • hiddenTest f + ContinuousMap.const _ ε

def sampleOne (S : Finset Pt) := if h : S.Nonempty then h.choose else (0 : Pt)

def charge (P : Finset Pt) (K p R B Δ : ℕ) (i : Pt) (r : ℕ × ℕ) (q : Pt) :=
  (region 0 (R+2*K)).indicator (fun _ => B * ((Δ:ℝ)+1))
    (site P q (i,sampleOne (band P (divisions P K) p i r)))

def owed (P : Finset Pt) (f : C(Ends,ℝ)) (B : ℕ) (ε : ℝ) (i : Index) :=
  (B:ℝ) * (if ¬ Visible P i.1 i.2 then f (abscissas i) else 0) + ε

def oscillates (f : C(Ends,ℝ)) (p : ℕ) (ε : ℝ) :=
  ∀ x y, dist x y < 1 / (p:ℝ) → dist (f x) (f y) < ε

variable {P : Finset Pt} {D : SimpleGraph Pt} {i j k : Pt} {L t Δ B p K : ℕ}
  {ε : ℝ} {f : C(Ends,ℝ)}


end
end BLBC.Sweep.Local
