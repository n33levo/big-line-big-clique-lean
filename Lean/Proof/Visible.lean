import Proof.Canonical
import Proof.Averages

/-! Restrict the canonical process to exactly the three visible measures
of page 19 together with the potentials and the centre. The integer
invariant conditional expectations for each projected intensity remain
the same after forgetting the extra joint marks. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1700000


open Spatial BLBC.Sweep.Local.Manuscript BLBC.Sweep.Local.Paper
open BLBC.Sweep.Local.Paper renaming observed → project

namespace Visible

def channel {Y : Type} [TopologicalSpace Y] (S : Set Details) (d : Details → Y)
    (p : ProbeTest) : Prop :=
  ∃ G : C(Pt × Y,ℝ), ∀ z : Marked, p.f z = if z.2 ∈ S then G (z.1,d z.2) else 0

def allowedProbe (p : ProbeTest) :=
  channel Set.univ marks p ∨ channel markedHidden pairAbscissas p ∨
    channel markedHidden tripleAbscissas p

abbrev Probe := {p : ProbeTest // allowedProbe p}
abbrev View := Pt × Signals × (Probe → ℝ)

lemma translated_channel {Y : Type} [TopologicalSpace Y] {S : Set Details} {d : Details → Y}
    {p : ProbeTest} (hp : channel S d p) (h : Pt) : channel S d (Manuscript.pull p h) := by
  obtain ⟨G,hG⟩ := hp
  exact ⟨⟨fun u => G (u.1-h,u.2),G.continuous.comp
    ((continuous_fst.sub continuous_const).prodMk continuous_snd)⟩,fun z => hG (displace h z)⟩

def movedProbe (h : Pt) (p : Probe) : Probe :=
  ⟨Manuscript.pull p.val h,by
    rcases p.property with hp|hp|hp
    · exact .inl (translated_channel hp h)
    · exact .inr (.inl (translated_channel hp h))
    · exact .inr (.inr (translated_channel hp h))⟩

def restrict (w : Canonical) : View := (w.1,w.2.1,fun p => w.2.2 p.val)
def read := restrict ∘ project
def translate (h : Pt) (w : View) : View :=
  (w.1,moved h w.2.1,fun p => w.2.2 (movedProbe h p))

def act (g : Site) := translate (vector g)
def law (π : ProbabilityMeasure Process) := (π : Measure Process).map read

lemma measurable_restrict : Measurable restrict :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk
    (.of_eval fun p => (measurable_pi_apply p.val).comp measurable_snd.snd))
lemma measurable_read : Measurable read := measurable_restrict.comp Paper.observed_meas
lemma measurable_translate (h : Pt) : Measurable (translate h) :=
  measurable_fst.prodMk (((moved_cont h).measurable.comp measurable_snd.fst).prodMk
    (.of_eval fun p => (measurable_pi_apply (movedProbe h p)).comp measurable_snd.snd))

def extend (w : View) : Canonical :=
  (w.1,w.2.1,fun p => if hp : allowedProbe p then w.2.2 ⟨p,hp⟩ else 0)

lemma right_inv (w : View) : restrict (extend w) = w := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext p
  simp [restrict,extend,p.property]

lemma compatible (h : Pt) (w : Canonical) :
    translate h (restrict w) = restrict (τ h w) := rfl

lemma act_zero (w : View) : act 0 w = w := by
  rw [← right_inv w,act,vector_zero,compatible,τ_zero]

lemma act_add (g h : Site) (w : View) : act g (act h w) = act (g+h) w := by
  rw [← right_inv w]
  simp only [act,compatible,vector_add,τ_add]

variable {π : ProbabilityMeasure Process}
  (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))
  (hs : ∀ h, MeasurePreserving (τ h) (canonicalLaw π) (canonicalLaw π))
  {ξ : Measure ℝ} (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ properMarks ξ ω)

include hs in
theorem stationary (h : Pt) : MeasurePreserving (translate h) (law π) (law π) := by
  have he : law π = (canonicalLaw π).map restrict := by
    rw [canonicalLaw,Measure.map_map measurable_restrict Paper.observed_meas]
    rfl
  refine ⟨measurable_translate _,?_⟩
  rw [he,Measure.map_map (measurable_translate _) measurable_restrict]
  change (canonicalLaw π).map (restrict ∘ τ h) = _
  rw [← Measure.map_map measurable_restrict (τ_meas _),(hs _).map_eq]

lemma allowed_cell {Y : Type} [TopologicalSpace Y] {S : Set Details} {d : Details → Y}
    (f : C(Details,ℝ)) (G : C(Y,ℝ)) (he : ∀ z, f z = if z ∈ S then G (d z) else 0)
    (n : ℕ) : channel S d (cellProbe f n) := by
  refine ⟨⟨fun u => lineCut n u.1.1 * lineCut n u.1.2 * G u.2,by unfold lineCut; fun_prop⟩,?_⟩
  intro z
  simp only [cellProbe,he,ContinuousMap.coe_mk]
  split <;> simp

def Value (f : C(Details,ℝ)) (w : View) := cellValue f (extend w)

lemma value_meas (f : C(Details,ℝ)) (hf : ∀ n, allowedProbe (cellProbe f n)) :
    Measurable (Value f) := by
  have he : Value f = fun w : View => limsup (fun n =>
      w.2.2 ⟨cellProbe f n,hf n⟩) atTop := by
    ext w
    simp [Value,cellValue,extend,hf]
  rw [he]
  exact Measurable.limsup (f := fun n (w : View) => w.2.2 ⟨cellProbe f n,hf n⟩)
    fun _ => (measurable_pi_apply _).comp measurable_snd.snd

lemma cell_restrict (f : C(Details,ℝ)) (hf : ∀ n, allowedProbe (cellProbe f n)) (w : Canonical) :
    Value f (restrict w) = cellValue f w := by
  simp [Value,extend,restrict,cellValue,hf]

include ht hs hw in
theorem conditional [IsFiniteMeasure (average π)] (f : C(Details,ℝ))
    (hf : ∀ n, allowedProbe (cellProbe f n)) :
    (law π)[Value f | invariant act] ∘ read =ᵐ[(π : Measure Process)]
      fun ω => ∫ z, f z ∂component π ω := by
  have h : ∀ᵐ ω ∂(π : Measure Process), ∀ g, Value f (act g (read ω)) = readCell f (shift g ω) := by
    filter_upwards [hw] with ω h g
    rw [act,read,Function.comp_apply,compatible,cell_restrict f hf]
    exact cellValue_eq h.1 h.2 g f
  exact (conditioned_factor ht measurable_read (fun g => stationary hs (vector g))
    act_zero act_add (readCell_int population_int f) (value_meas f hf) h).trans
    (component_condExp (π := π) f)

def onPairs (f : C(Both,ℝ)) : C(Details,ℝ) :=
  ⟨fun z => f (marks z),f.continuous.comp (continuous_fst.prodMk continuous_snd.fst)⟩

def onHidden {Y : Type} [TopologicalSpace Y] {d : Details → Y} (hd : Continuous d)
    (f : C(Y,ℝ)) : C(Details,ℝ) :=
  ⟨markedHidden.indicator (f ∘ d),
    (show IsClopen markedHidden from ⟨(isClosed_discrete {true}).preimage flags_cont,
      (isOpen_discrete {true}).preimage flags_cont⟩).continuous_indicator (f.continuous.comp hd)⟩

lemma onHidden_eq {Y : Type} [TopologicalSpace Y] {d : Details → Y} (hd : Continuous d)
    (f : C(Y,ℝ)) (z : Details) :
    onHidden hd f z = if z ∈ markedHidden then f (d z) else 0 := rfl

lemma hidden_integral {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {d : Details → Y} (hd : Continuous d) (f : C(Y,ℝ)) (ν : Measure Details) :
    (∫ z, onHidden hd f z ∂ν) = ∫ z, f z ∂(ν.restrict markedHidden).map d := by
  change (∫ z, markedHidden.indicator (f ∘ d) z ∂ν) = _
  rw [integral_indicator markedHidden_meas,
    integral_map hd.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  rfl

def MeanTests (π : ProbabilityMeasure Process) :=
  (∀ f : C(Both,ℝ),
    (law π)[Value (onPairs f) | invariant act] ∘ read =ᵐ[(π : Measure Process)]
      fun ω => ∫ z, f z ∂intensityM (component π ω)) ∧
  (∀ f : C(Pt,ℝ),
    (law π)[Value (onHidden pairAbscissas_cont f) | invariant act] ∘ read =ᵐ[(π : Measure Process)]
      fun ω => ∫ z, f z ∂hiddenCount (component π ω)) ∧
  (∀ f : C(Triple,ℝ),
    (law π)[Value (onHidden tripleAbscissas_cont f) | invariant act] ∘ read =ᵐ[(π : Measure Process)]
      fun ω => ∫ z, f z ∂tripleCount (component π ω))

include ht hs hw in
theorem three_means [IsFiniteMeasure (average π)] : MeanTests π := by
  refine ⟨fun f => ?_,fun f => ?_,fun f => ?_⟩
  · apply (conditional ht hs hw (onPairs f) (fun n => .inl
      (allowed_cell (onPairs f) f (d := marks) (by intro z; simp [onPairs]) n))).trans
    filter_upwards with ω
    rw [intensityM,integral_map (show Measurable marks from measurable_fst.prodMk measurable_snd.fst).aemeasurable
      f.continuous.aestronglyMeasurable]
    rfl
  · exact (conditional ht hs hw (onHidden pairAbscissas_cont f)
      (fun n => .inr (.inl (allowed_cell _ f (onHidden_eq _ _) n)))).trans
      (.of_forall fun _ => hidden_integral _ _ _)
  · exact (conditional ht hs hw (onHidden tripleAbscissas_cont f)
      (fun n => .inr (.inr (allowed_cell _ f (onHidden_eq _ _) n)))).trans
      (.of_forall fun _ => hidden_integral _ _ _)

def fluxValue (i : Test) (b : Bool) (w : View) := canonicalFlux i b (extend w)

lemma fluxValue_meas (i : Test) (b : Bool) : Measurable (fluxValue i b) := by
  have he : Measurable (withSignals ∘ extend) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd.fst)
  exact ((face_meas i b _).sub (face_meas i b _)).comp he

include ht hs in
theorem flux_mean (i : Test) (b : Bool) :
    (law π)[fluxValue i b | invariant act] ∘ read =ᵐ[(π : Measure Process)]
      Manuscript.gradient π i b := by
  have he : ∀ᵐ ω ∂(π : Measure Process), ∀ g,
      fluxValue i b (act g (read ω)) = flux i b (shift g ω) :=
    ae_of_all _ fun _ _ => rfl
  rw [Manuscript.gradient,cellDerivative_eq]
  exact conditioned_factor ht measurable_read (fun g => stationary hs (vector g))
    act_zero act_add (flux_int π _ _) (fluxValue_meas i b) he

def G (π : ProbabilityMeasure Process) (i : Test) (v : View) : Pt :=
  ((law π)[fluxValue i true | invariant act] v,(law π)[fluxValue i false | invariant act] v)

lemma G_meas (π : ProbabilityMeasure Process) (i : Test) : Measurable (G π i) := by
  have he (b : Bool) : Measurable ((law π)[fluxValue i b | invariant act]) :=
    stronglyMeasurable_condExp.measurable.mono (invariant_le act) le_rfl
  exact (he _).prodMk (he _)

include ht hs in
theorem G_eq : ∀ᵐ ω ∂(π : Measure Process), ∀ i, G π i (read ω) = projectedG π i ω := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [flux_mean ht hs i true,flux_mean ht hs i false,projectedG_eq ht hs]
    with ω h₁ h₂ he
  rw [he]
  exact Prod.ext h₁ h₂

end Visible

end
end BLBC.Sweep.Local.AsWritten
