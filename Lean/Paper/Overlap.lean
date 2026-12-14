import Paper.Nested

/-! Lemma 13.2, equation (13.1) and the nested-interval argument. -/
namespace BLBC.Sweep.Layers.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 750000
open Local Second
variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {ω : Process} {φ : ℕ → ℕ} {ν : Measure Details} [IsFiniteMeasure ν]
  {l r : ℝ}

def fits (ξ : Measure ℝ) (ω : Process) (a : Pt) (z : EndMark) : Prop :=
  transverseAt ξ ω z = lineHeight a z.1

lemma fits_meas (ξ : Measure ℝ) (ω : Process) (a : Pt) :
    MeasurableSet {z : EndMark | fits ξ ω a z} := by
  simp only [fits,lineHeight,transverseAt,transverse]
  exact measurableSet_eq_fun (by fun_prop) (by fun_prop)

lemma equation_13_1 (s : Scene ξ ω φ) (ha : OnPlane ω φ ν)
    (hp : pairCount ν = gapProduct ξ (intensityScale ξ)) (hg : ∀ᵐ d ∂ν, Good ξ d)
    (hr : rich ξ l r) :
    ∃ a ∈ normals, ∀ᵐ z ∂endpointLaw ν, z.1 ∈ Icc l r → signAt ξ ω a z = 0 := by
  obtain ⟨a,hn,he⟩ := both_signs (s := s) ha hr
  refine ⟨a,hn,?_⟩
  have ho : ∀ᵐ z ∂endpointLaw ν, z.1 ∈ Ioo l r → signAt ξ ω a z = 0 := by
    apply (endpoints_ae ?_).mpr
    · filter_upwards [Measure.support_mem_ae,hg] with d hd hg'
      exact ⟨he d hd false (good_endpoint hg' false).1,
        he d hd true (good_endpoint hg' true).1⟩
    · simp only [imp_iff_not_or,Set.ofPred_or,signAt,transverseAt,transverse,valueAt]
      exact (measurable_fst measurableSet_Ioo).compl.union
        (measurableSet_eq_fun (by fun_prop) measurable_const)
  have h (x : ℝ) : ∀ᵐ z ∂endpointLaw ν, z.1 ≠ x :=
    (same_null s.unit_ae hp (measurableSet_singleton x).compl).mp (away ξ x)
  filter_upwards [ho,h l,h r] with z hz h₁ h₂
  exact fun hx => hz ⟨lt_of_le_of_ne hx.1 (Ne.symm h₁),lt_of_le_of_ne hx.2 h₂⟩

theorem lemma_13_2 (s : Scene ξ ω φ) (ha : OnPlane ω φ ν)
    (hp : pairCount ν = gapProduct ξ (intensityScale ξ)) (hg : ∀ᵐ d ∂ν, Good ξ d)
    (hr : rich ξ l r) :
    ∃ α β : ℝ, ∀ᵐ z ∂endpointLaw ν, z.1 ∈ Icc l r →
      transverseAt ξ ω z = α + β*z.1 := by
  obtain ⟨a,hn,he⟩ := equation_13_1 s ha hp hg hr
  have hv : a.2.2 ≠ 0 := by
    intro hz
    have h₀ : ∀ᵐ z ∂endpointLaw ν, z.1 ∈ Ioo l r → a.1 + a.2.1*z.1 = 0 := by
      filter_upwards [he] with z h hl
      simpa [signAt,valueAt,hz] using h (Ioo_subset_Icc_self hl)
    obtain ⟨hs,ht⟩ := linear_zero s.unit_ae hp hr.2.1 h₀
    exact (normal_ne hn).elim (· hs) fun h => h.elim (· ht) (· hz)
  refine ⟨-a.1/a.2.2,-a.2.1/a.2.2,?_⟩
  filter_upwards [he] with z hz hx
  have h := hz hx
  unfold signAt valueAt at h
  field_simp
  linarith

theorem component_line {ξ : Measure ℝ} {ω : Process} {φ : ℕ → ℕ} {ν : Measure Details}
    [IsProbabilityMeasure ξ] [NullSingletonClass ξ] [IsFiniteMeasure ν]
    (s : Scene ξ ω φ) (ha : OnPlane ω φ ν)
    (hp : pairCount ν = gapProduct ξ (intensityScale ξ)) (hg : ∀ᵐ d ∂ν, Good ξ d) :
    OnLine ξ ω ν := by
  obtain ⟨u,v,hr,hsub,hfull⟩ := nested s.unit_ae
  choose α β hfit using fun n => lemma_13_2 s ha hp hg (hr n)
  have agree (n : ℕ) : α n = α 0 ∧ β n = β 0 := by
    have he : ∀ᵐ z ∂endpointLaw ν, z.1 ∈ Ioo (u 0) (v 0) →
        (α n - α 0) + (β n - β 0)*z.1 = 0 := by
      filter_upwards [hfit 0,hfit n] with z h₀ hn hx
      have ha := Ioo_subset_Icc_self hx
      have h := (hn (hsub 0 n (Nat.zero_le _) ha)).symm.trans (h₀ ha)
      linarith
    obtain ⟨h,h'⟩ := linear_zero s.unit_ae hp (hr 0).2.1 he
    exact ⟨sub_eq_zero.mp h,sub_eq_zero.mp h'⟩
  let a : Pt := (β 0,α 0)
  have htotal : ∀ᵐ z ∂endpointLaw ν, fits ξ ω a z := by
    have hm : MeasurableSet {x | ∃ n, x ∈ Icc (u n) (v n)} := by
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion fun _ => measurableSet_Icc
    filter_upwards [(same_null s.unit_ae hp hm).mp hfull,ae_all_iff.mpr hfit] with z hz hh
    obtain ⟨n,hn⟩ := hz
    exact (hh n hn).trans (by simp [a,lineHeight,(agree n).1,(agree n).2,add_comm])
  exact ⟨a,(endpoints_ae (fits_meas ξ ω a)).mp htotal⟩

end
end BLBC.Sweep.Layers.Paper
