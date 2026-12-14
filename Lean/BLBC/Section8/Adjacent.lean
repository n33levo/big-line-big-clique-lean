import BLBC.Section8.Scores

/-!
# Multiplicities of the adjacent pairs of a hidden pair

The original pair and both pairs involving its blocker have the
same strict-prefix site. Hence their three cell indices agree even
on boundaries.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


open BoundedContinuousFunction

def tripleAbscissas (z : Details) : Triple := (z.1.1,z.2.2.2.1,z.2.1.1)
def branch (b : Bool) := if b then leftRanks else rightRanks
def tripleCount (ν : Measure Details) := (ν.restrict markedHidden).map tripleAbscissas

lemma tripleAbscissas_cont : Continuous tripleAbscissas := by unfold tripleAbscissas; fun_prop
lemma branch_cont (b : Bool) : Continuous (branch b) := by
  cases b
  · change Continuous rightRanks
    unfold rightRanks
    fun_prop
  · change Continuous leftRanks
    unfold leftRanks
    fun_prop

instance tripleCount_finite (ν : Measure Details) [IsFiniteMeasure ν] :
    IsFiniteMeasure (tripleCount ν) := by unfold tripleCount; infer_instance

lemma triple_outer (ν : Measure Details) :
    (tripleCount ν).map outerRanks = hiddenCount ν := by
  rw [tripleCount,Measure.map_map outer_meas tripleAbscissas_cont.measurable]
  rfl

lemma hidden_le (ν : Measure Details) : hiddenCount ν ≤ pairCount ν := by
  apply Measure.le_iff.mpr
  intro S hs
  rw [hiddenCount,pairCount,Measure.map_apply pairAbscissas_cont.measurable hs,
    Measure.map_apply pairAbscissas_cont.measurable hs]
  exact Measure.restrict_le_self _

def sideTest (b : Bool) (g : Pt →ᵇ ℝ) : C(Details,ℝ) :=
  ⟨markedHidden.indicator (fun z => g (branch b (tripleAbscissas z))),by
    have h : IsClopen markedHidden :=
      ⟨(isClosed_discrete {true}).preimage flags_cont,(isOpen_discrete {true}).preimage flags_cont⟩
    exact h.continuous_indicator (g.continuous.comp ((branch_cont b).comp tripleAbscissas_cont))⟩

def mainTest (g : Pt →ᵇ ℝ) : C(Details,ℝ) :=
  ⟨g ∘ pairAbscissas,g.continuous.comp pairAbscissas_cont⟩

variable {P : Finset Pt} {D : SimpleGraph Pt} {v : Pt → Pt} {q : Pt} {h : Grid}
  {L : ℕ} {l : Index}


lemma side_site (b : Bool) (hl : l ∈ hidden P) (q : Pt) :
    site P q (side P b l) = site P q l := by
  have h := Second.origin_blocker (mem_pairs.mp (mem_filter.mp hl).1).2.2 (middle_spec hl).2
  cases b <;> simp [site,side,h]

lemma side_cluster (b : Bool) (hl : l ∈ cluster P h q ∩ hidden P) :
    side P b l ∈ cluster P h q := by
  obtain ⟨hl,hp⟩ := Finset.mem_inter.mp hl
  exact cluster_iff.mpr ⟨side_mem b hp,(congrArg grid (side_site b hp q)).trans (cluster_iff.mp hl).2⟩


end
end BLBC.Sweep.Local
