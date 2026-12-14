import Manuscript.Realization
import BLBC.Section8.Physical

/-! A joint observation consists of the centre, every recentered potential
and the integrals against any countable family of continuous compactly
supported functions of position and the full mark. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

structure ProbeTest where
  f : Marked → ℝ
  cont : Continuous f
  compact : HasCompactSupport f

def displace (h : Pt) : Marked ≃ₜ Marked where
  toFun z := (z.1-h,z.2)
  invFun z := (z.1+h,z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := (continuous_fst.sub continuous_const).prodMk continuous_snd
  continuous_invFun := (continuous_fst.add continuous_const).prodMk continuous_snd

def pull (F : ProbeTest) (h : Pt) : ProbeTest :=
  ⟨F.f ∘ displace h,F.cont.comp (displace h).continuous,F.compact.comp_homeomorph _⟩

def evaluate (F : ProbeTest) (ω : Process) :=
  ∑ g ∈ box (spatial_bound F.compact).choose,
    ∑ k ∈ Finset.range (size ω g), F.f (atSlot ω g k)

lemma evaluate_eq (F : ProbeTest) {ω : Process} (h : validLists ω) :
    evaluate F ω = ∫ z, F.f z ∂counting ω :=
  (integral_box h F.cont F.compact (spatial_bound F.compact).choose_spec).symm

lemma evaluate_meas (F : ProbeTest) : Measurable (evaluate F) := by
  refine Finset.measurable_fun_sum _ fun g _ => ?_
  let G := fun z : Process × ℕ => ∑ k ∈ Finset.range z.2, F.f (atSlot z.1 g k)
  have hG : Measurable G := measurable_from_prod_countable_left fun n =>
    Finset.measurable_fun_sum (Finset.range n) fun k _ =>
      F.cont.measurable.comp (atSlot_cont g k).measurable
  exact hG.comp (measurable_id.prodMk (size_meas g))

lemma evaluate_cont (F : ProbeTest) {ω : Process} (hf : finiteLists ω) :
    ContinuousAt (evaluate F) ω := by
  unfold evaluate
  refine tendsto_finsetSum _ fun g _ => ?_
  have hs := (stops_open g _).eventually_mem ((stops_iff ω g _).mpr ⟨hf _,rfl⟩)
  apply (continuous_finsetSum (Finset.range (size ω g))
    (fun k _ => F.cont.comp (atSlot_cont g k))).continuousAt.congr
  filter_upwards [hs] with y hy
  rw [((stops_iff _ _ _).mp hy).2]
  rfl

def moved (h : Pt) (u : Signals) : Signals := fun i =>
  ⟨recenter h (u i).val,recenter_mem _ (u i).property⟩

lemma moved_cont (h : Pt) : Continuous (moved h) :=
  continuous_pi fun i =>
    ((recenter_cont _).comp (continuous_subtype_val.comp (continuous_apply i))).subtype_mk _

abbrev Observation := Pt × Signals × (ℕ → ℝ)

def tests (F : ℕ → ProbeTest) (h δ : Pt) (ω : Process) : Observation :=
  (ω.1+δ,moved h ω.2.2,fun i => evaluate (pull (F i) h) ω)

lemma tests_meas (F : ℕ → ProbeTest) (h δ : Pt) : Measurable (tests F h δ) :=
  (measurable_fst.add measurable_const).prodMk (((moved_cont h).measurable.comp
    measurable_snd.snd).prodMk (Measurable.of_eval fun _ => evaluate_meas _))

lemma tests_tendsto (F : ℕ → ProbeTest) (h : Pt) {δ : ℕ → Pt} (hd : Tendsto δ atTop (𝓝 0))
    {ω : Process} (hf : finiteLists ω) :
    Tendsto (fun z : ℕ × Process => tests F h (δ z.1) z.2) (atTop ×ˢ 𝓝 ω)
      (𝓝 (tests F h 0 ω)) := by
  have hv : Tendsto (fun z : ℕ × Process => z.2) (atTop ×ˢ 𝓝 ω) (𝓝 ω) := tendsto_snd
  exact (hv.fst_nhds.add (hd.comp tendsto_fst)).prodMk_nhds
    ((((moved_cont h).tendsto _).comp hv.snd_nhds.snd_nhds).prodMk_nhds
      (tendsto_pi_nhds.mpr fun _ => (evaluate_cont _ hf).tendsto.comp hv))

lemma tests_raw (F : ℕ → ProbeTest) (h : Pt) {P : Finset Pt} (hn : 0 < P.card)
    (hs : ∀ p ∈ P, p ∈ square) (D : SimpleGraph Pt) (v : Pt → Pt) (q : Pt) :
    tests F h ((P.card:ℝ)⁻¹ • h) (raw P D v q) =
      tests F 0 0 (raw P D v (atOffset P.card q h)) := by
  refine Prod.ext (add_zero _).symm (Prod.ext ?_ ?_)
  · have e (u : Signals) : moved 0 u = u := by
      funext i
      apply Subtype.ext
      ext z
      have hz : (u i).val 0 = 0 := (u i).property.2
      simp [moved,recenter,hz]
    change moved h (signals P q) = moved 0 (signals P (atOffset P.card q h))
    rw [e]
    funext i
    exact Subtype.ext (translate_pointed _ _ _ _)
  · funext i
    simp only [tests,evaluate_eq _ (valid_raw _ _ _ _)]
    rw [physical_sum hs _ _ _ (pull (F i) h).cont (pull (F i) h).compact,
      physical_sum hs _ _ _ (pull (F i) 0).cont (pull (F i) 0).compact]
    apply sum_congr rfl
    intro j _
    have e : site P (atOffset P.card q h) j = site P q j - h := by
      unfold site zoom atOffset
      rw [← sub_sub,smul_sub,smul_inv_smul₀ (by positivity : (P.card:ℝ) ≠ 0)]
    simp [pull,displace,physical,e]

end
end BLBC.Sweep.Local.Manuscript
