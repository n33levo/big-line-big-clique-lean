import Paper.Action
import Manuscript.Linear
import BLBC.Section8.Spatial
import Proof.Functional

/-! Pages 20–21. Relate conditional expectations on the auxiliary
record space to the integer-translation invariant σ-field on the
canonical process. The latter observes the centre, the potentials and
the marked measure through its continuous compactly supported tests. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1700000


open Spatial BLBC.Sweep.Local.Manuscript BLBC.Sweep.Local.Paper
open BLBC.Sweep.Local.Paper renaming observed → project

def lineCut (n : ℕ) (x : ℝ) :=
  max 0 (min 1 (min (((n:ℝ)+1)*x+1) (((n:ℝ)+1)*(1-x))))

lemma cut_off (n : ℕ) (x : ℝ) (h : 1 < |x|) : lineCut n x = 0 := by
  apply max_eq_left
  apply le_trans (min_le_right _ _)
  rcases lt_abs.mp h with h|h
  · exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  · exact (min_le_left _ _).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

lemma cut_limit (x : ℝ) : ∀ᶠ n in atTop, lineCut n x = if x ∈ Set.Ico (0:ℝ) 1 then 1 else 0 := by
  by_cases hx : x ∈ Set.Ico (0:ℝ) 1
  · rw [ite_eq_left hx]
    obtain ⟨a,b⟩ := hx
    obtain ⟨m,hm⟩ := exists_nat_gt (1 / (1-x))
    filter_upwards [eventually_ge_atTop m] with n hn
    have he : 1 ≤ ((n:ℝ)+1)*(1-x) := by
      have := (div_lt_iff₀ (sub_pos.mpr b)).mp hm
      have he : (m:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    rw [lineCut,min_eq_left (le_min (le_add_of_nonneg_left (mul_nonneg (by positivity) a)) he),
      max_eq_right zero_le_one]
  rw [ite_eq_right hx]
  by_cases ha : x < 0
  · obtain ⟨m,hm⟩ := exists_nat_gt (1 / (-x))
    filter_upwards [eventually_ge_atTop m] with n hn
    apply max_eq_left
    apply (min_le_right _ _).trans
    apply (min_le_left _ _).trans
    have := (div_lt_iff₀ (neg_pos.mpr ha)).mp hm
    have he : (m:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have he := le_of_not_gt fun h => hx ⟨not_lt.mp ha,h⟩
  exact .of_forall fun n => max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he))))

def cellProbe (f : C(Details,ℝ)) (n : ℕ) : ProbeTest where
  f z := lineCut n z.1.1 * lineCut n z.1.2 * f z.2
  cont := by unfold lineCut; fun_prop
  compact := by
    apply (spatial_compact 1).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (spatial_compact 1).isClosed
    intro z hz
    change max ‖z.1.1‖ ‖z.1.2‖ ≤ 1
    by_contra! he
    apply hz
    rcases lt_max_iff.mp he with h|h <;> simp [cut_off n _ h]

def cellValue (f : C(Details,ℝ)) (w : Canonical) :=
  limsup (fun n => w.2.2 (cellProbe f n)) atTop

lemma cellValue_meas (f : C(Details,ℝ)) : Measurable (cellValue f) :=
  Measurable.limsup (f := fun n (w : Canonical) => w.2.2 (cellProbe f n))
    fun _ => (measurable_pi_apply _).comp measurable_snd.snd

lemma cellValue_eq {ω : Process} {ξ : Measure ℝ} (hw : validLists ω) (hp : properMarks ξ ω)
    (g : Grid) (f : C(Details,ℝ)) :
    cellValue f (τ (vector g) (project ω)) = readCell f (shift g ω) := by
  let R := 1 + ‖vector g‖
  have he (n : ℕ) (z : Marked) (hz : R < ‖z.1‖) :
      (Manuscript.pull (cellProbe f n) (vector g)).f z = 0 := by
    have h : 1 < ‖z.1 - vector g‖ := by
      unfold R at hz
      linarith [norm_le_norm_sub_add z.1 (vector g)]
    have hs : (cellProbe f n).f (displace (vector g) z) = 0 := by
      change 1 < max |(z.1-vector g).1| |(z.1-vector g).2| at h
      change lineCut n (z.1-vector g).1 * lineCut n (z.1-vector g).2 * f z.2 = 0
      rcases lt_max_iff.mp h with h|h <;> rw [cut_off n _ h] <;> ring
    exact hs
  have hsum (n : ℕ) : (τ (vector g) (project ω)).2.2 (cellProbe f n) =
      ∑ h ∈ box R, ∑ k ∈ Finset.range (size ω h),
        (Manuscript.pull (cellProbe f n) (vector g)).f (atSlot ω h k) :=
    (evaluate_eq _ hw).trans (integral_box hw (Manuscript.pull _ _).cont
      (Manuscript.pull _ _).compact (he n))
  have hslot (h : Grid) (k : ℕ) (hk : k ∈ Finset.range (size ω h)) :
      ∀ᶠ n in atTop, (Manuscript.pull (cellProbe f n) (vector g)).f (atSlot ω h k) =
        if h = g then f (detail (shift h ω) k) else 0 := by
    let z := (atSlot ω h k).1 - vector g
    have hh : z ∈ unitCell ↔ h = g :=
      window_iff.trans (by rw [slot_grid hp ((hw h k).mpr (Finset.mem_range.mp hk))])
    filter_upwards [cut_limit z.1,cut_limit z.2] with n hx hy
    rw [detail_shift]
    change lineCut n z.1 * lineCut n z.2 * f (atSlot ω h k).2 = _
    rw [hx,hy]
    by_cases h₁ : z.1 ∈ Set.Ico (0:ℝ) 1
    · by_cases h₂ : z.2 ∈ Set.Ico (0:ℝ) 1
      · rw [ite_eq_left h₁,ite_eq_left h₂,ite_eq_left (hh.mp ⟨h₁,h₂⟩),one_mul,one_mul]
      rw [ite_eq_right h₂,ite_eq_right (fun e => h₂ (hh.mpr e).2),mul_zero,zero_mul]
    rw [ite_eq_right h₁,ite_eq_right (fun e => h₁ (hh.mpr e).1),zero_mul,zero_mul]
  have hg : g ∈ box R := by
    have hw : vector g ∈ window g := by simp [window,unitCell]
    rw [← window_iff.mp hw]
    exact grid_mem (R := R) (by unfold R; linarith)
  apply Tendsto.limsup_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_all_finset (box R)).mpr fun h _ =>
    (eventually_all_finset _).mpr (hslot h)] with n hn
  rw [hsum,Finset.sum_eq_single_of_mem g hg (fun h hh hne => Finset.sum_eq_zero
    (fun k hk => (hn h hh k hk).trans (ite_eq_right hne))),readCell,size_shift]
  exact sum_congr rfl fun k hk => ((hn g hg k hk).trans (ite_eq_left rfl)).symm

def translations (g : Site) := τ (vector g)

lemma trans_zero (w : Canonical) : translations 0 w = w := by
  rw [translations,vector_zero,τ_zero]

lemma trans_add (g h : Site) (w : Canonical) :
    translations g (translations h w) = translations (g+h) w := by
  simp only [translations,vector_add,τ_add]

variable {π : ProbabilityMeasure Process}
  (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))
  (hs : ∀ g, MeasurePreserving (τ g) (canonicalLaw π) (canonicalLaw π))

include ht in
theorem conditioned_factor {W : Type} [MeasurableSpace W]
    {T : Site → W → W} {p : Process → W} (hp : Measurable p)
    (hm : ∀ g, MeasurePreserving (T g) ((π : Measure Process).map p) ((π : Measure Process).map p))
    (hz : ∀ w, T 0 w = w) (ha : ∀ g h w, T g (T h w) = T (g+h) w)
    {Z : Process → ℝ} {F : W → ℝ} (hi : Integrable Z (π : Measure Process))
    (hF : Measurable F) (he : ∀ᵐ ω ∂(π : Measure Process), ∀ g, F (T g (p ω)) = Z (shift g ω)) :
    ((π : Measure Process).map p)[F | invariant T] ∘ p =ᵐ[(π : Measure Process)]
      (π : Measure Process)[Z | invariant shift] := by
  have hi' : Integrable F ((π : Measure Process).map p) := by
    rw [integrable_map_measure hF.aestronglyMeasurable hp.aemeasurable]
    refine hi.congr ?_
    filter_upwards [he] with ω h
    simpa only [hz,shift_zero,Function.comp_apply] using (h 0).symm
  let A := fun n : ℕ => Spatial.rect T n n 0 F
  let B := fun n : ℕ => Spatial.rect shift n n 0 Z
  have h₀ : IsProbabilityMeasure ((π : Measure Process).map p) := inferInstance
  have hA : TendstoInMeasure ((π : Measure Process).map p) A atTop
      (((π : Measure Process).map p)[F | invariant T]) :=
    rect_in_measure hm hz ha hi' (fun _ => 0) tendsto_id tendsto_id
  have hB : TendstoInMeasure (π : Measure Process) B atTop
      ((π : Measure Process)[Z | invariant shift]) :=
    rect_in_measure ht shift_zero shift_add hi (fun _ => 0) tendsto_id tendsto_id
  have hp' : TendstoInMeasure (π : Measure Process) (fun n => A n ∘ p) atTop
      ((((π : Measure Process).map p)[F | invariant T]) ∘ p) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hA ε hε)
      (fun _ => zero_le) ?_
    intro n
    exact Measure.le_map_apply (μ := (π : Measure Process)) hp.aemeasurable
      {w | ε ≤ edist (A n w) (((π : Measure Process).map p)[F | invariant T] w)}
  refine tendstoInMeasure_ae_unique hp' (hB.congr (fun n => ?_) .rfl)
  filter_upwards [he] with ω h
  simp only [A,B,Function.comp_apply,Spatial.rect,h]

variable {ξ : Measure ℝ} (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ properMarks ξ ω)

include ht hs hw in
theorem canonical_values [IsFiniteMeasure (average π)] (f : C(Details,ℝ)) :
    (canonicalLaw π)[cellValue f | invariant translations] ∘ project =ᵐ[(π : Measure Process)]
      (π : Measure Process)[readCell f | invariant shift] := by
  have h : ∀ᵐ ω ∂(π : Measure Process), ∀ g,
      cellValue f (translations g (project ω)) = readCell f (shift g ω) :=
    hw.mono fun _ h g => cellValue_eq h.1 h.2 g f
  exact conditioned_factor ht Paper.observed_meas (fun g => hs (vector g))
    trans_zero trans_add (readCell_int population_int f) (cellValue_meas f) h

include ht hs hw in
theorem canonical_marks [IsFiniteMeasure (average π)] (f : C(Details,ℝ)) :
    (canonicalLaw π)[cellValue f | invariant translations] ∘ project =ᵐ[(π : Measure Process)]
      fun ω => ∫ z, f z ∂component π ω :=
  (canonical_values ht hs hw f).trans (component_condExp (π := π) f)

def withSignals (w : Canonical) : Process := (w.1,(fun _ _ => padding),w.2.1)
def canonicalFlux (i : Test) (b : Bool) := flux i b ∘ withSignals

lemma flux_observable (i : Test) (b : Bool) : Measurable (canonicalFlux i b) := by
  have hm : Measurable withSignals :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd.fst)
  exact ((face_meas i b _).sub (face_meas i b _)).comp hm

include ht hs in
theorem canonical_gradient (i : Test) (b : Bool) :
    (canonicalLaw π)[canonicalFlux i b | invariant translations] ∘ project =ᵐ[(π : Measure Process)]
      Manuscript.gradient π i b := by
  have he : ∀ᵐ ω ∂(π : Measure Process), ∀ g,
      canonicalFlux i b (translations g (project ω)) = flux i b (shift g ω) :=
    ae_of_all _ fun _ _ => rfl
  rw [Manuscript.gradient,cellDerivative_eq]
  exact conditioned_factor ht Paper.observed_meas (fun g => hs (vector g))
    trans_zero trans_add (flux_int π _ _) (flux_observable i b) he

def projectedG (π : ProbabilityMeasure Process) (i : Test) (ω : Process) : Pt :=
  ((canonicalLaw π)[canonicalFlux i true | invariant translations] (project ω),
   (canonicalLaw π)[canonicalFlux i false | invariant translations] (project ω))

lemma projectedG_meas (π : ProbabilityMeasure Process) (i : Test) :
    Measurable (projectedG π i) := by
  have he (b : Bool) : Measurable ((canonicalLaw π)[canonicalFlux i b | invariant translations]) :=
    stronglyMeasurable_condExp.measurable.mono (invariant_le translations) le_rfl
  exact ((he _).comp Paper.observed_meas).prodMk ((he _).comp Paper.observed_meas)

include ht hs in
lemma projectedG_eq : ∀ᵐ ω ∂(π : Measure Process), ∀ i, projectedG π i ω = Manuscript.G π i ω := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [canonical_gradient ht hs i true,canonical_gradient ht hs i false] with ω h₁ h₂
  exact Prod.ext h₁ h₂

def projectedCell (π : ProbabilityMeasure Process) (ω : Process) (f : rationalTests) :=
  (canonicalLaw π)[cellValue f | invariant translations] (project ω)

include ht hs hw in
theorem canonical_riesz [IsFiniteMeasure (average π)] :
    ∀ᵐ ω ∂(π : Measure Process), (∀ f, projectedCell π ω f = evaluations π ω f) ∧
      IsFiniteMeasure (component π ω) ∧ (∀ f : rationalTests,
        (∫ z, (f : C(Details,ℝ)) z ∂component π ω) = projectedCell π ω f) ∧
      ∀ ν : Measure Details, IsFiniteMeasure ν →
        (∀ f : rationalTests, (∫ z, (f : C(Details,ℝ)) z ∂ν) = projectedCell π ω f) →
        ν = component π ω := by
  have h : ∀ᵐ ω ∂(π : Measure Process), ∀ f, projectedCell π ω f = evaluations π ω f :=
    ae_all_iff.mpr fun f => canonical_values ht hs hw f
  filter_upwards [h,component_is_riesz π] with ω hω he
  obtain ⟨ν,rfl',hi,hv,hu⟩ := he
  subst ν
  exact ⟨hω,hi,fun f => (hv f).trans (hω f).symm,fun μ hμ hm =>
    hu μ hμ (fun f => (hm f).trans (hω f))⟩

end
end BLBC.Sweep.Local.AsWritten
