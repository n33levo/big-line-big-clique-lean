import BLBC.Section8.Mesh

/-!
# Spatial averaging of the entire marked process without ergodicity

The same deterministic subsequence works for all compactly supported
continuous tests, all signals and all compact sets. Marks include
both velocities and the hidden-pair and blocker data.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


variable {ω : Process} {ξ : Measure ℝ} {φ : ℕ → ℕ} {ν : Measure Details} [IsFiniteMeasure ν]
  {F : Marked → ℝ}

def OnPlane (ω : Process) (φ : ℕ → ℕ) (ν : Measure Details) :=
  ∀ F : Marked → ℝ, Continuous F → HasCompactSupport F →
    Tendsto (fun k => ∫ z, F z ∂scaled ω (φ k).factorial) atTop (𝓝 (∫ z, F z ∂volume.prod ν))

lemma scaled_upper (hw : validLists ω) (hp : properMarks ξ ω) (hφ : StrictMono φ)
    (ha : OnSquares ω φ ν) (hf : Continuous F) (hs : HasCompactSupport F)
    {b : ℝ} (hb : (∫ z, F z ∂volume.prod ν) < b) :
    ∀ᶠ k in atTop, (∫ z, F z ∂scaled ω (φ k).factorial) < b := by
  obtain ⟨R,hR⟩ := spatial_bound hs
  let μ := (volume : Measure Pt).prod ν
  let K := spatial (R+2)
  have hc := spatial_compact (R+2)
  have ht : Tendsto (fun ε : ℝ => (∫ z, F z ∂μ) + μ.real K * (2*ε)) (𝓝[>] 0)
      (𝓝 (∫ z, F z ∂μ)) := by
    have h : Tendsto (fun ε : ℝ => (∫ z, F z ∂μ) + μ.real K * (2*ε)) (𝓝[>] 0)
        (𝓝 ((∫ z, F z ∂μ) + μ.real K * (2*0))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.mul
        nhdsWithin_le_nhds))
    simpa only [mul_zero,add_zero] using h
  obtain ⟨ε,hb',he⟩ := ((ht.eventually_lt_const hb).and self_mem_nhdsWithin).exists
  obtain ⟨d,S,f,hl,hu⟩ := upper_mesh hf hs hR he
  have hi : Integrable (K.indicator (fun _ => 2*ε)) μ :=
    (integrable_indicator_iff hc.measurableSet).mpr (integrableOn_const hc.measure_lt_top.ne)
  have h : (∫ z, stairs d S f z ∂μ) < b := by
    refine lt_of_le_of_lt (integral_mono (stairs_int _ _ _)
      ((hf.integrable_of_hasCompactSupport hs).add hi) hu) ?_
    simp only [Pi.add_apply]
    rw [integral_add (hf.integrable_of_hasCompactSupport hs) hi,
      integral_indicator hc.measurableSet,setIntegral_const,smul_eq_mul]
    exact hb'
  filter_upwards [(stairs_limit hw hp hφ ha d S f).eventually_lt_const h] with k hk
  have := scaled_local hw (Nat.factorial_pos (φ k))
  exact lt_of_le_of_lt (integral_mono (hf.integrable_of_hasCompactSupport hs) (stairs_int _ _ _) hl) hk

theorem scaled_vague (hw : validLists ω) (hp : properMarks ξ ω) (hφ : StrictMono φ)
    (ha : OnSquares ω φ ν) : OnPlane ω φ ν := by
  intro F hf hs
  refine tendsto_order.mpr ⟨?_,fun _ hb => scaled_upper hw hp hφ ha hf hs hb⟩
  intro a ha'
  have he : (∫ z, (-F) z ∂volume.prod ν) < -a := by simpa only [Pi.neg_apply,integral_neg,neg_lt_neg_iff] using ha'
  filter_upwards [scaled_upper hw hp hφ ha hf.neg hs.neg he] with k hk
  simpa only [Pi.neg_apply,integral_neg,neg_lt_neg_iff] using hk

theorem spatial_averaging {π : ProbabilityMeasure Process} [IsFiniteMeasure (average π)]
    (ht : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω ∧ properMarks ξ ω) :
    ∃ (G : Test → Process → Pt) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ i, Measurable (G i)) ∧
      ∀ᵐ ω ∂(π : Measure Process), IsFiniteMeasure (component π ω) ∧
        OnSquares ω φ (component π ω) ∧ OnPlane ω φ (component π ω) ∧
        OnCompacts ω φ (fun i => G i ω) := by
  obtain ⟨G,φ,hφ,hG,ha⟩ := joint_averages ht
  refine ⟨G,φ,hφ,hG,?_⟩
  filter_upwards [hw,ha] with ω hv h
  have := h.1
  exact ⟨h.1,h.2.1,scaled_vague hv.1 hv.2 hφ h.2.1,h.2.2⟩

end
end BLBC.Sweep.Local

