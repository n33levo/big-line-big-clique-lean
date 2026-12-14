import BLBC.Section8.LocalOrder
import BLBC.Section8.Stairs
import Paper.Multiplicity

/-! Pages 19–21. Keep the spatial coordinate when passing to the three
measures. M retains both compactified velocities. H and T retain the
abscissas of the blocked pair and its chosen blocker. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1700000


abbrev Both := CompactMark × CompactMark

def pairMarks (z : Marked) : Pt × Both := (z.1,z.2.1,z.2.2.1)
def pairLoc (z : Marked) : Pt × Pt := (z.1,pairAbscissas z.2)
def tripleLoc (z : Marked) : Pt × Triple := (z.1,tripleAbscissas z.2)
def hiddenSet : Set Marked := Prod.snd ⁻¹' markedHidden
def face (b : Bool) (z : Pt × Triple) := (z.1,branch b z.2)
def outer (z : Pt × Triple) := (z.1,outerRanks z.2)
def forget (z : Pt × Both) : Pt × Pt := (z.1,z.2.1.1,z.2.2.1)

lemma pairMarks_cont : Continuous pairMarks := by unfold pairMarks; fun_prop
lemma pairLoc_cont : Continuous pairLoc :=
  continuous_fst.prodMk (pairAbscissas_cont.comp continuous_snd)
lemma tripleLoc_cont : Continuous tripleLoc :=
  continuous_fst.prodMk (tripleAbscissas_cont.comp continuous_snd)
lemma face_cont (b : Bool) : Continuous (face b) :=
  continuous_fst.prodMk ((branch_cont b).comp continuous_snd)
lemma hidden_clopen : IsClopen hiddenSet :=
  ⟨(isClosed_discrete {true}).preimage (flags_cont.comp continuous_snd),
    (isOpen_discrete {true}).preimage (flags_cont.comp continuous_snd)⟩

def M (μ : Measure Marked) := μ.map pairMarks
def H (μ : Measure Marked) := (μ.restrict hiddenSet).map pairLoc
def T (μ : Measure Marked) := (μ.restrict hiddenSet).map tripleLoc
def P (μ : Measure Marked) := μ.map pairLoc

lemma forget_M (μ : Measure Marked) : (M μ).map forget = P μ := by
  have h : Continuous forget := by unfold forget; fun_prop
  rw [M,Measure.map_map h.measurable pairMarks_cont.measurable]
  rfl

lemma outer_T (μ : Measure Marked) : (T μ).map outer = H μ := by
  have h : Measurable outer := measurable_fst.prodMk (outer_meas.comp measurable_snd)
  rw [T,Measure.map_map h tripleLoc_cont.measurable]
  rfl

lemma blocked_le (μ : Measure Marked) : H μ ≤ P μ := by
  apply Measure.le_iff.mpr
  intro S hs
  rw [H,P,Measure.map_apply pairLoc_cont.measurable hs,Measure.map_apply pairLoc_cont.measurable hs]
  exact Measure.restrict_le_self _

def Vague {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (m : ℕ → Measure X) (μ : Measure X) :=
  ∀ F : X → ℝ, Continuous F → HasCompactSupport F →
    Tendsto (fun n => ∫ z, F z ∂m n) atTop (𝓝 (∫ z, F z ∂μ))

lemma project_limit {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {m : ℕ → Measure Marked} {μ : Measure Marked}
    (hv : Vague m μ) {g : Marked → Pt × Y} (hg : Continuous g)
    (hl : ∀ z, (g z).1 = z.1) {S : Set Marked} (hs : IsClopen S) :
    Vague (fun n => ((m n).restrict S).map g) ((μ.restrict S).map g) := by
  intro F hF hc
  obtain ⟨R,hR⟩ := hc.isCompact.exists_bound_of_continuousOn continuous_fst.continuousOn
  have hb : HasCompactSupport (S.indicator (F ∘ g)) := by
    apply (spatial_compact R).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (spatial_compact R).isClosed
    intro z hz
    have hx : F (g z) ≠ 0 := by
      intro h
      exact hz (by simp [Set.indicator,Function.comp,h])
    change ‖z.1‖ ≤ R
    rw [← hl z]
    exact hR _ (subset_tsupport F hx)
  have e (ν : Measure Marked) : (∫ z, F z ∂(ν.restrict S).map g) =
      ∫ z, S.indicator (F ∘ g) z ∂ν := by
    rw [integral_map hg.measurable.aemeasurable hF.aestronglyMeasurable,
      integral_indicator hs.isClosed.measurableSet]
    rfl
  simp_rw [e]
  exact hv _ (hs.continuous_indicator (hF.comp hg)) hb

def ThreeLimits (m : ℕ → Measure Marked) (μ : Measure Marked) :=
  Vague (M ∘ m) (M μ) ∧ Vague (H ∘ m) (H μ) ∧ Vague (T ∘ m) (T μ)

theorem three_limits {m : ℕ → Measure Marked} {μ : Measure Marked} (hv : Vague m μ) :
    ThreeLimits m μ := by
  have h := project_limit hv pairMarks_cont (fun _ => rfl) isClopen_univ
  simp only [Measure.restrict_univ] at h
  exact ⟨h,project_limit hv pairLoc_cont (fun _ => rfl) hidden_clopen,
    project_limit hv tripleLoc_cont (fun _ => rfl) hidden_clopen⟩

end
end BLBC.Sweep.Local.AsWritten
