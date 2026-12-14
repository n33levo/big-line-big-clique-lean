import Proof.Continuity
import Proof.Polish
import Proof.Tight
import Proof.Balls
import Proof.Translation
import Paper.LocalLimit

/-! Page 20. The full-plane extension used in each finite law is the
projected potential. Pass its actual translates to the coupled limit. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1650000

open BLBC.Sweep.Local.Manuscript BLBC.Sweep.Local.Paper

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}
  {P J : Finset Pt} {Del : SimpleGraph Pt} {i : Pt} {L t Δ B p R n : ℕ}
  {r : ℕ × ℕ}

lemma actual_projection (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square)
    (hn : 2 ≤ P.card) (q : Pt) (i : Test) :
    ⇑(signals P q i).val = magnified P q i := by
  funext z
  change (P.card:ℝ) * (extension P i (atOffset P.card q z) - extension P i q) = _
  rw [extension_projection P i hx hs hn _, extension_projection P i hx hs hn _]
  rfl

lemma actual_limit (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    {q : ℕ → Pt} {K : Set Pt} (i : Test) (u : Pt → ℝ) :
    TendstoUniformlyOn (fun n => (signals (A n) (q n) i).val) u atTop K ↔
    TendstoUniformlyOn (fun n => magnified (A n) (q n) i) u atTop K := by
  have h : ∀ᶠ n in atTop, EqOn ⇑(signals (A n) (q n) i).val (magnified (A n) (q n) i) K := by
    filter_upwards [hn.eventually (eventually_ge_atTop 2)] with n h
    rw [actual_projection (hx n) (hs n) h]
    exact Set.eqOn_refl _ _
  exact ⟨fun hu => hu.congr h,fun hu => hu.congr (h.mono fun _ e => e.symm)⟩

theorem full_local_limit (hc : IsCompact Q) (hv : 0 < volume Q) (hconv : Convex ℝ Q)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hd : ∀ n, DegBound (A n) (D n) Δ)
    (v : ℕ → Pt → Pt) :
    ∃ (m : ProbabilityMeasure Pt) (π : ProbabilityMeasure Process) (φ : ℕ → ℕ),
      (m : Measure Pt) = centers Q ∧ StrictMono φ ∧
      Tendsto (fun n => law m (A (φ n)) (D (φ n)) (v (φ n))) atTop (𝓝 π) ∧
      π.map Prod.fst = m ∧
      (∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process)) ∧
      (∀ (F : ℕ → ProbeTest) (h : Pt), AEMeasurable (readProcess F h) (π : Measure Process) ∧
        (π : Measure Process).map (readProcess F h) = (π : Measure Process).map (readProcess F 0)) ∧
      (∃ (j : ℕ → ℕ) (q : ℕ → Manuscript.Ω → Pt), StrictMono j ∧
        (∀ n, MeasurePreserving (q n) (space π) (m : Measure Pt)) ∧
        ∀ᵐ z ∂space π, (∀ n, q n z ∈ Q) ∧
          Tendsto (fun n => raw (A (j n)) (D (j n)) (v (j n)) (q n z)) atTop (𝓝 z.1) ∧
          cleanWindows (A ∘ j) (D ∘ j) (fun n => q n z)) ∧
      ∀ᵐ ω ∂(π : Measure Process), ω.1 ∈ Q ∧ validLists ω ∧ clear ω ∧
        IsLocallyFiniteMeasure (counting ω) ∧
        ∃ (j : ℕ → ℕ) (q : ℕ → Pt), Tendsto j atTop atTop ∧ (∀ n, q n ∈ Q) ∧
          Tendsto (fun n => raw (A (j n)) (D (j n)) (v (j n)) (q n)) atTop (𝓝 ω) ∧
          Tendsto q atTop (𝓝 ω.1) ∧
          (∀ F : Marked → ℝ, Continuous F → HasCompactSupport F →
            Tendsto (fun n => ∑ i ∈ pairs (A (j n)),
              F (physical (A (j n)) (D (j n)) (v (j n)) (q n) i)) atTop
              (𝓝 (∫ z, F z ∂counting ω))) ∧
          (∀ i : Test, ∀ K : Set Pt, IsCompact K →
            TendstoUniformlyOn (fun n => (signals (A (j n)) (q n) i).val)
              (ω.2.2 i).val atTop K) ∧
          ∀ R : ℝ, ∀ᶠ n in atTop,
            (hits (A (j n)) (pairs (A (j n))) (closedBall 0 R) (q n)).card ≤
              ∑ h ∈ box R, size ω h ∧
            ∀ i ∈ pairs (A (j n)), ‖site (A (j n)) (q n) i‖ ≤ R →
              ¬ (D (j n)).Adj i.1 i.2 := by
  let m : ProbabilityMeasure Pt := ⟨centers Q,centers_prob hc hv⟩
  have hm : (m : Measure Pt) = centers Q := rfl
  have hq : ∀ᵐ q ∂(m : Measure Pt), q ∈ Q := centers_mem hc
  obtain ⟨π,φ,hφ,ht,he,hv'⟩ := joint_prokhorov hm hc hq hv A D v
  have hn' : Tendsto (fun n => (A (φ n)).card) atTop atTop := hn.comp hφ.tendsto_atTop
  have ht' : Tendsto (fun n => law m ((A ∘ φ) n) ((D ∘ φ) n) ((v ∘ φ) n)) atTop (𝓝 π) := ht
  obtain ⟨j,q,hj,hmp,h⟩ := coupled hc hq ht' he
  obtain ⟨k,hk,hc'⟩ := discard (A := (A ∘ φ) ∘ j) (D := (D ∘ φ) ∘ j)
    hm hv (hn'.comp hj.tendsto_atTop) (fun _ => hd _) hmp
  let a := φ ∘ j ∘ k
  have ha : StrictMono a := hφ.comp (hj.comp hk)
  let y := q ∘ k
  have hcoupled : ∀ᵐ z ∂space π, z.1.1 ∈ Q ∧ (∀ n, y n z ∈ Q) ∧
      Tendsto (fun n => raw (A (a n)) (D (a n)) (v (a n)) (y n z)) atTop (𝓝 z.1) ∧
      cleanWindows (A ∘ a) (D ∘ a) (fun n => y n z) := by
    filter_upwards [h,hc'] with z hz hw
    exact ⟨hz.1,fun n => hz.2.1 _,hz.2.2.comp hk.tendsto_atTop,hw⟩
  have hf := hv'.mono fun ω h => ((valid_equiv ω).mp h).1
  refine ⟨m,π,φ,hm,hφ,ht,he,AsWritten.stationary hm hc hv hconv (A := A ∘ φ) hn' ht',
    AsWritten.real_stationarity hm hc hv hconv (A := A ∘ φ) hn' (fun _ => hs _) ht' hv',
    ⟨a,y,ha,fun n => hmp (k n),hcoupled.mono fun _ h => h.2⟩,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hcoupled,hf,hv'] with ω hω hw hv''
  obtain ⟨u,hQ,hmem,hu,hd'⟩ := hω.exists
  let l := fun n => y n (ω,u)
  have hu' : Tendsto (fun n => raw ((A ∘ a) n) ((D ∘ a) n) ((v ∘ a) n) (l n))
      atTop (𝓝 ω) := hu
  have hclear := clear_limit (v := v ∘ a) hd' hu'
  refine ⟨hQ,hv'',hclear,counting_locally_finite hv'',a,l,ha.tendsto_atTop,hmem,hu',
    hu'.fst_nhds,?_,signal_convergence hu',bounded_region hu' hw hclear⟩
  intro F hF hK
  exact (live_vague hu' (fun _ => valid_raw _ _ _ _) hv'' _ hF hK).congr' (.of_forall fun n =>
    physical_sum (hs (a n)) _ _ _ hF hK)


lemma recovered (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    {ω : Process} (h : OnWindows Q A D v ω) : Realized Q A D v ω := by
  obtain ⟨j,q,hj,hq,hr,hc,hv,hu,_,ht⟩ := h
  refine ⟨j,q,hj,hq,hr,hc,hv,?_,ht⟩
  intro i K hK
  exact (actual_limit (A := A ∘ j) (fun _ => hx _) (fun _ => hs _) (hn.comp hj) (q := q) i _).mpr (hu i K hK)

theorem canonical_limit (hc : IsCompact Q) (hv : 0 < volume Q) (hconv : Convex ℝ Q)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hd : ∀ n, DegBound (A n) (D n) Δ)
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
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
  obtain ⟨m,π,φ,hm,hφ,ht,he,hst,hreal,hco,hw⟩ := AsWritten.full_local_limit hc hv hconv hn hs hd v
  have hvalid : ∀ᵐ ω ∂(π : Measure Process), validLists ω := hw.mono fun _ h => h.2.1
  refine ⟨m,π,φ,hm,hφ,ht,he,hst,translation_invariant hvalid hreal,hco,?_⟩
  filter_upwards [hw] with ω h
  obtain ⟨hQ,hv',hcl,hf,j,q,hj,hq,hr,hc',hvg,hu,hb⟩ := h
  let _ := TopologicalSpace.metrizableSpaceMetric Details
  let u := fun n => raw (A (j n)) (D (j n)) (v (j n)) (q n)
  have hu' (n) : validLists (u n) := valid_raw _ _ _ _
  have hl : ∀ n, IsLocallyFiniteMeasure (counting (u n)) := fun n => counting_locally_finite (hu' n)
  have hint (S : Set Marked) (hS : IsCompact (closure S)) (n : ℕ) : ∃ k : ℕ, counting (u n) S = k := by
    obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn continuous_fst.continuousOn
    exact integer_mass (hu' n) (r₀ := R) (fun z hz => hR z (subset_closure hz))
  obtain ⟨hcount,hfinite,hevent⟩ := counting_limit (m := fun n => counting (u n))
    (ρ := counting ω) (live_vague hr hu' hv') hint
  refine ⟨hQ,hv',hcl,hf,?_,hcount,hfinite,fun _ _ hs => integer_mass hv' hs⟩
  refine ⟨j,q,hj,hq,hr,hc',hvg,?_,?_,hb⟩
  · intro i K hK
    exact (actual_limit (A := A ∘ j) (fun _ => hx _) (fun _ => hs _) (hn.comp hj) (q := q) i _).mp (hu i K hK)
  · intro s r₀ hs hb
    exact hevent s ((spatial_compact r₀).of_isClosed_subset isClosed_closure
      (closure_minimal hs (spatial_compact r₀).isClosed)) hb

end
end BLBC.Sweep.Local.AsWritten
