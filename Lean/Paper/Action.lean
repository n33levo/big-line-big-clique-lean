import Paper.Canonical

/-! §10.2. The translation action on the canonical observation space. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset BLBC.Sweep.Local.Manuscript
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1500000
variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}
  {P J : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {r : ℕ × ℕ}

def τ (h : Pt) (w : Canonical) : Canonical :=
  (w.1,moved h w.2.1,fun F => w.2.2 (Manuscript.pull F h))

lemma τ_meas (h : Pt) : Measurable (τ h) :=
  measurable_fst.prodMk (((moved_cont h).measurable.comp measurable_snd.fst).prodMk
    (.of_eval fun F => (measurable_pi_apply (Manuscript.pull F h)).comp measurable_snd.snd))

lemma τ_zero (w : Canonical) : τ 0 w = w := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    apply Subtype.ext
    ext z
    have hz : (w.2.1 i).val 0 = 0 := (w.2.1 i).property.2
    simp [τ,moved,recenter,hz]
  · funext F
    have he : Manuscript.pull F 0 = F := by
      cases F
      simp [Manuscript.pull,displace,Function.comp_def]
    exact congrArg w.2.2 he

lemma τ_add (h k : Pt) (w : Canonical) : τ (h+k) w = τ h (τ k w) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    apply Subtype.ext
    ext z
    simp [τ,moved,recenter,add_assoc]
  · funext F
    apply congrArg w.2.2
    simp [Manuscript.pull,displace,Function.comp_def,sub_sub,add_comm h k]

def observed (ω : Process) : Canonical := (ω.1,ω.2.2,fun F => evaluate F ω)

lemma observed_meas : Measurable observed :=
  measurable_fst.prodMk (measurable_snd.snd.prodMk (.of_eval fun _ => evaluate_meas _))

lemma observed_eq {ω : Process} (hw : validLists ω) (h : Pt) :
    τ h (observed ω) = readAll h ω :=
  Prod.ext rfl (Prod.ext rfl (funext fun _ => evaluate_eq _ hw))

def canonicalLaw (π : ProbabilityMeasure Process) := (π : Measure Process).map observed

theorem translation_invariant (hv : ∀ᵐ ω ∂(π : Measure Process), validLists ω)
    (hr : ∀ (F : ℕ → ProbeTest) (h : Pt), AEMeasurable (readProcess F h) (π : Measure Process) ∧
      (π : Measure Process).map (readProcess F h) = (π : Measure Process).map (readProcess F 0))
    (h : Pt) : MeasurePreserving (τ h) (canonicalLaw π) (canonicalLaw π) := by
  refine ⟨τ_meas h,?_⟩
  have e (a : Pt) : τ a ∘ observed =ᵐ[(π : Measure Process)] readAll a :=
    hv.mono fun _ hw => observed_eq hw a
  unfold canonicalLaw
  rw [Measure.map_map (τ_meas h) observed_meas,Measure.map_congr (e h),
    all_stationary hv hr h,← Measure.map_congr (e 0)]
  simp only [Function.comp_def,τ_zero]

end
end BLBC.Sweep.Local.Paper
