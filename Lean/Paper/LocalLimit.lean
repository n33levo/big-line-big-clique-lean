import Paper.Multiplicity
import Paper.Windows
import Paper.Action
import BLBC.Section8.Lemma81

/-! §10.1–2. Conclusions for the same process, centre and realization. -/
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

def OnWindows (Q : Set Pt) (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (v : ℕ → Pt → Pt)
    (ω : Process) : Prop :=
  ∃ (j : ℕ → ℕ) (q : ℕ → Pt), Tendsto j atTop atTop ∧ (∀ n, q n ∈ Q) ∧
    Tendsto (fun n => raw (A (j n)) (D (j n)) (v (j n)) (q n)) atTop (𝓝 ω) ∧
    Tendsto q atTop (𝓝 ω.1) ∧
    (∀ F : Marked → ℝ, Continuous F → HasCompactSupport F →
      Tendsto (fun n => ∑ i ∈ pairs (A (j n)),
        F (physical (A (j n)) (D (j n)) (v (j n)) (q n) i)) atTop
        (𝓝 (∫ z, F z ∂counting ω))) ∧
    (∀ i : Test, ∀ K : Set Pt, IsCompact K →
      TendstoUniformlyOn (fun n => magnified (A (j n)) (q n) i)
        (ω.2.2 i).val atTop K) ∧
    (∀ (s : Set Marked) (r₀ : ℝ), s ⊆ spatial r₀ → counting ω (frontier s) = 0 →
      ∀ᶠ n in atTop, counting (raw (A (j n)) (D (j n)) (v (j n)) (q n)) s = counting ω s) ∧
    ∀ R : ℝ, ∀ᶠ n in atTop,
      (hits (A (j n)) (pairs (A (j n))) (closedBall 0 R) (q n)).card ≤
        ∑ h ∈ box R, size ω h ∧
      ∀ i ∈ pairs (A (j n)), ‖site (A (j n)) (q n) i‖ ≤ R →
        ¬ (D (j n)).Adj i.1 i.2


lemma recovered (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    {δ : ℝ} (hd : 0 < δ) (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ Second.polygon (A n))
    {ω : Process} (h : OnWindows Q A D v ω) : Realized Q A D v ω := by
  obtain ⟨j,q,hj,hq,hr,hc,hv,hu,_,ht⟩ := h
  refine ⟨j,q,hj,hq,hr,hc,hv,?_,ht⟩
  intro i K hK
  exact (projected_iff (A := A ∘ j) (fun _ => hx _) (fun _ => hs _) (hn.comp hj)
    hd (hj.eventually hin) hq hK i _).mpr (hu i K hK)

theorem canonical_limit (hc : IsCompact Q) (hv : 0 < volume Q)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hd : ∀ n, DegBound (A n) (D n) Δ)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    {δ : ℝ} (hd' : 0 < δ) (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ Second.polygon (A n))
    (v : ℕ → Pt → Pt) :
    ∃ (m : ProbabilityMeasure Pt) (π : ProbabilityMeasure Process) (φ : ℕ → ℕ),
      (m : Measure Pt) = centers Q ∧ StrictMono φ ∧
      Tendsto (fun n => law m (A (φ n)) (D (φ n)) (v (φ n))) atTop (𝓝 π) ∧
      π.map Prod.fst = m ∧
      (∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process)) ∧
      (∀ h, MeasurePreserving (τ h) (canonicalLaw π) (canonicalLaw π)) ∧
      (∃ (j : ℕ → ℕ) (q : ℕ → Manuscript.Ω → Pt), StrictMono j ∧
        (∀ n, MeasurePreserving (q n) (space π) (m : Measure Pt)) ∧
        ∀ᵐ z ∂space π, (∀ n, q n z ∈ Q) ∧
          Tendsto (fun n => raw (A (j n)) (D (j n)) (v (j n)) (q n z)) atTop (𝓝 z.1) ∧
          cleanWindows (A ∘ j) (D ∘ j) (fun n => q n z)) ∧
      ∀ᵐ ω ∂(π : Measure Process), ω.1 ∈ Q ∧ validLists ω ∧ clear ω ∧
        IsLocallyFiniteMeasure (counting ω) ∧ OnWindows Q A D v ω ∧
        (∀ z ∈ (counting ω).support, ∃ n : ℕ, 0 < n ∧ counting ω {z} = n) ∧
        (∀ s, IsCompact s → ((counting ω).support ∩ s).Finite) ∧
        (∀ s r₀, s ⊆ spatial r₀ → ∃ n : ℕ, counting ω s = n) := by
  obtain ⟨m,π,φ,hm,hφ,ht,he,hst,hreal,hco,hw⟩ := full_local_limit hc hv hn hs hd v
  have hvalid : ∀ᵐ ω ∂(π : Measure Process), validLists ω := hw.mono fun _ h => h.2.1
  refine ⟨m,π,φ,hm,hφ,ht,he,hst,translation_invariant hvalid hreal,hco,?_⟩
  filter_upwards [hw] with ω h
  obtain ⟨hQ,hv',hcl,hf,j,q,hj,hq,hr,hc',hvg,hu,hb⟩ := h
  refine ⟨hQ,hv',hcl,hf,?_,fun _ hz => support_count hv' hz,
    fun _ hk => support_finite hv' hk,fun _ _ hs => integer_mass hv' hs⟩
  refine ⟨j,q,hj,hq,hr,hc',hvg,?_,?_,hb⟩
  · intro i K hK
    exact (projected_iff (A := A ∘ j) (fun _ => hx _) (fun _ => hs _) (hn.comp hj)
      hd' (hj.eventually hin) hq hK i _).mp (hu i K hK)
  · intro s r₀ hs hb
    exact continuity_count (A := A ∘ j) (D := D ∘ j) (v := v ∘ j) (q := q) hr hv' hs hb

end
end BLBC.Sweep.Local.Paper
