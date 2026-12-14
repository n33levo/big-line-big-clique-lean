import Manuscript.Deletions
import Manuscript.Stationary
/-! §10. A single theorem records the common probability space, marked
stationarity for all real translations, the integer action and the
pointwise consequences for the finite configurations. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1450000

variable {Q : Set Pt} {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {Δ : ℕ} {m : ProbabilityMeasure Pt} {π : ProbabilityMeasure Process}

theorem full_local_limit (hc : IsCompact Q) (hv : 0 < volume Q)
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
      (∃ (j : ℕ → ℕ) (q : ℕ → Ω → Pt), StrictMono j ∧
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
  obtain ⟨π,φ,hφ,ht,he⟩ := joint_subseq hc hq A D v
  have hn' : Tendsto (fun n => (A (φ n)).card) atTop atTop := hn.comp hφ.tendsto_atTop
  have ht' : Tendsto (fun n => law m ((A ∘ φ) n) ((D ∘ φ) n) ((v ∘ φ) n)) atTop (𝓝 π) := ht
  have hf := finite_ae hm hv (A := A ∘ φ) hn' ht'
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
  have hv' : ∀ᵐ ω ∂(π : Measure Process), validLists ω := by
    filter_upwards [Measure.ae_ae_of_ae_prod hcoupled,hf] with ω hω hw
    obtain ⟨u,_,_,hu,_⟩ := hω.exists
    exact valid_of_limit (A := A ∘ a) (D := D ∘ a) (v := v ∘ a)
      (q := fun n => y n (ω,u)) hu hw
  refine ⟨m,π,φ,hm,hφ,ht,he,stationary hm hc hv (A := A ∘ φ) hn' ht',
    real_stationarity hm hc hv (A := A ∘ φ) hn' (fun _ => hs _) ht' hv',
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
  exact (vague hu' hw hF hK).congr' (.of_forall fun n =>
    physical_sum (hs (a n)) _ _ _ hF hK)

theorem local_limit (hc : IsCompact Q) (hv : 0 < volume Q)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hd : ∀ n, DegBound (A n) (D n) Δ)
    (v : ℕ → Pt → Pt) :
    ∃ (m : ProbabilityMeasure Pt) (π : ProbabilityMeasure Process) (φ : ℕ → ℕ),
      (m : Measure Pt) = centers Q ∧ StrictMono φ ∧
      Tendsto (fun n => law m (A (φ n)) (D (φ n)) (v (φ n))) atTop (𝓝 π) ∧
      π.map Prod.fst = m ∧
      (∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process)) ∧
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
  obtain ⟨m,π,φ,hm,hφ,ht,he,hg,_,_,hw⟩ := full_local_limit hc hv hn hs hd v
  exact ⟨m,π,φ,hm,hφ,ht,he,hg,hw⟩

end
end BLBC.Sweep.Local.Manuscript
