import Paper.Ramps
/-! Identify the discontinuous weighted integral at each fixed radius
and squeeze its large-radius limit by continuous mark tests. -/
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
open BLBC.Sweep.Manuscript.First
open BLBC.Sweep.Paper
open BLBC.Sweep.Paper renaming rect → rankBox
variable {f g : C(Ends,ℝ)}
open BoundedContinuousFunction
variable {S : Set Pt} {ω : Process} {ν : Measure Details} {φ : ℕ → ℕ}


def low (S : Set Pt) (B j : ℕ) := probe (lower S j) (upper S j) B
def high (S : Set Pt) (B j : ℕ) := probe (upper S j) (lower S j) B

def Z (S : Set Pt) (B : ℕ) (hr : 0 < R) (ω : Process) :=
  liminf (fun j => deficitAt (low S B j) hr ω) atTop

lemma Z_meas (S B) (hr : 0 < R) : Measurable (Z S B hr) :=
  Measurable.liminf (fun j => deficit_measurable (low S B j) hr)

lemma Z_exact (hw : validLists ω) (he : clearAt π ω S) (B : ℕ) (hr : 0 < R) :
    Tendsto (fun j => deficitAt (low S B j) hr ω) atTop
      (𝓝 (∫ z, tent z.1 * exactTest S B z.2 ∂scaled ω R)) := by
  let := scaled_local hw hr
  have hi : Integrable (fun z : Marked => tent z.1) (scaled ω R) := by
    rw [show (fun z : Marked => tent z.1) = Manuscript.joint 1 by funext z; simp [Manuscript.joint]]
    exact (joint_cont (1 : C(Details,ℝ))).integrable_of_hasCompactSupport
      (μ := scaled ω R) (joint_compact 1)
  simp_rw [deficit_eq _ _ hw]
  exact probe_limits measurable_snd hi (he.2 R) (lower_mem S) (upper_mem S)
    lower_limit upper_limit B

lemma to_Z (hw : validLists ω) (he : clearAt π ω S) (B : ℕ) (hr : 0 < R) :
    Tendsto (fun j => deficitAt (low S B j) hr ω) atTop (𝓝 (Z S B hr ω)) := by
  have h := Z_exact hw he B hr
  rwa [Z,h.liminf_eq]

lemma low_high (hw : validLists ω) (he : clearAt π ω S) (B j : ℕ) (hr : 0 < R) :
    deficitAt (low S B j) hr ω ≤ Z S B hr ω ∧ Z S B hr ω ≤ deficitAt (high S B j) hr ω := by
  let := scaled_local hw hr
  have hi (g : C(Details,ℝ)) := (joint_cont g).integrable_of_hasCompactSupport
    (μ := scaled ω R) (joint_compact g)
  have hm {f g a b : C(Ends,ℝ)} (h : ∀ z, f z ≤ a z) (h' : ∀ z, b z ≤ g z) :
      deficitAt (probe f g B) hr ω ≤ deficitAt (probe a b B) hr ω := by
    rw [deficit_eq _ _ hw,deficit_eq _ _ hw]
    refine integral_mono (hi _) (hi _) fun z => mul_le_mul_of_nonneg_left ?_ (tent_nn z.1)
    rw [probe_eq,probe_eq]
    apply sub_le_sub (h _)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    split
    · exact h' _
    · exact le_rfl
  constructor
  · apply ge_of_tendsto (to_Z hw he B hr)
    filter_upwards [eventually_ge_atTop j] with k hk
    have hδ : radius k ≤ radius j := by unfold radius; gcongr
    have hu (T : Set Pt) (z) : upper T k z ≤ upper T j z :=
      thickenedIndicator_mono (rad_pos k) (rad_pos j) hδ T (xy z)
    exact hm (f := lower S j) (g := upper S j) (a := lower S k) (b := upper S k)
      (fun z => sub_le_sub_left (hu Sᶜ z) _) (hu S)
  · apply le_of_tendsto (to_Z hw he B hr)
    filter_upwards with k
    exact hm (f := lower S k) (g := upper S k) (a := upper S j) (b := lower S j)
      (fun z => (approx S k z).1.trans (approx S j z).2)
      (fun z => (approx S j z).1.trans (approx S k z).2)

lemma Z_limit (hw : validLists ω) (he : clearAt π ω S)
    [IsFiniteMeasure (component π ω)] (ha : OnPlane ω φ (component π ω)) (B : ℕ) :
    Tendsto (fun k => Z S B (Nat.factorial_pos (φ k)) ω) atTop
      (𝓝 ((∫ x, tent x) * ∫ z, exactTest S B z ∂component π ω)) := by
  have h1 : Tendsto (fun j => ∫ z, low S B j z ∂component π ω) atTop
      (𝓝 (∫ z, exactTest S B z ∂component π ω)) := by
    simpa only [one_mul,id_eq,low,high] using probe_limits (μ := component π ω) measurable_id
      (integrable_const (1:ℝ)) he.1 (lower_mem S) (upper_mem S) lower_limit upper_limit B
  have h2 : Tendsto (fun j => ∫ z, high S B j z ∂component π ω) atTop
      (𝓝 (∫ z, exactTest S B z ∂component π ω)) := by
    simpa only [one_mul,id_eq,low,high] using probe_limits (μ := component π ω) measurable_id
      (integrable_const (1:ℝ)) he.1 (upper_mem S) (lower_mem S) upper_limit lower_limit B
  apply tendsto_order.mpr
  constructor
  · intro a h
    obtain ⟨j,hj⟩ := ((h1.const_mul _).eventually_const_lt h).exists
    filter_upwards [(deficit_limit hw ha (low S B j)).eventually_const_lt hj] with k hk
      using hk.trans_le (low_high hw he B j _).1
  · intro a h
    obtain ⟨j,hj⟩ := ((h2.const_mul _).eventually_lt_const h).exists
    filter_upwards [(deficit_limit hw ha (high S B j)).eventually_lt_const hj] with k hk
      using (low_high hw he B j _).2.trans_lt hk

end
end BLBC.Sweep.Local.Paper
