import Proof.Radon

/-! Page 19. The countable family contains mass cutoffs and products
of those cutoffs with a dense sequence for compact-open convergence.
The coordinate map is closed by compactness on locally bounded sets. -/

namespace BLBC.Sweep.Local.Radons
open Classical MeasureTheory Filter Topology Set Metric TopologicalSpace
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
local notation "Tests" => CompactlySupportedContinuousMap X ℝ

def bump (n : ℕ) : Tests :=
  (cutoff _ ((CompactExhaustion.choice X).isCompact n)).choose

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma bump_one (n : ℕ) : ∀ x ∈ CompactExhaustion.choice X n, bump n x = 1 :=
  (cutoff _ ((CompactExhaustion.choice X).isCompact n)).choose_spec.1

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma bump_pos (n : ℕ) : (0 : Tests) ≤ bump n :=
  (cutoff _ ((CompactExhaustion.choice X).isCompact n)).choose_spec.2

def sample (n : ℕ) (g : C(X,ℝ)) : Tests :=
  ⟨(bump n).toContinuousMap * g,(bump n).hasCompactSupport.mul_right⟩

omit [T2Space X] in
lemma action_continuous (m : Space X) (n : ℕ) :
    Continuous fun g : C(X,ℝ) => action m (sample n g) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  have ht := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (show Tendsto (fun a => a) (𝓝 g) (𝓝 g) from tendsto_id) _ (bump n).hasCompactSupport
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let a := action m (bump n)
  have ha : 0 ≤ a := (action m).map_nonneg (bump_pos n)
  let c := ε / (a+1)
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht c hc] with f hf
  have h : ∀ x, |(sample n f - sample n g) x| ≤ c * bump n x := by
    intro x
    change |bump n x * f x - bump n x * g x| ≤ _
    by_cases hx : x ∈ tsupport (bump n : Tests)
    · have hb : 0 ≤ bump n x := bump_pos n x
      have hfg : |f x - g x| ≤ c := by
        rw [abs_sub_comm,← Real.dist_eq]
        exact (hf x hx).le
      rw [← mul_sub,abs_mul,abs_of_nonneg hb,mul_comm c]
      exact mul_le_mul_of_nonneg_left hfg hb
    have hb : bump n x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
    simp [hb]
  have he := abs_action m _ _ _ h
  rw [map_sub] at he
  rw [Real.dist_eq]
  refine he.trans_lt ?_
  change c * a < ε
  have e : c * (a+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

def denseTest : ℕ → C(X,ℝ)
  | 0 => 1
  | n+1 => denseSeq _ n

omit [T2Space X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma denseTest_dense : DenseRange (denseTest (X := X)) :=
  (denseRange_denseSeq _).mono fun _ hx => by
    obtain ⟨n,rfl⟩ := hx
    exact ⟨n+1,rfl⟩

def coords (m : Space X) (p : ℕ × ℕ) := action m (sample p.1 (denseTest p.2))

lemma coords_continuous : Continuous (coords (X := X)) :=
  continuous_pi fun p => (continuous_apply (sample p.1 (denseTest p.2))).comp eval_embedding.continuous

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma sample_cover (f : Tests) : ∃ n, sample n f.toContinuousMap = f := by
  obtain ⟨n,hn⟩ := (CompactExhaustion.choice X).exists_superset_of_isCompact f.hasCompactSupport
  refine ⟨n,?_⟩
  ext x
  change bump n x * f x = f x
  by_cases hx : x ∈ tsupport f
  · rw [bump_one n x (hn hx),one_mul]
  have hf : f x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
  rw [hf,mul_zero]

theorem coords_injective : Function.Injective (coords (X := X)) := by
  intro m ν h
  apply eval_injective
  ext f
  obtain ⟨n,hn⟩ := sample_cover f
  have hall (g : C(X,ℝ)) : action m (sample n g) = action ν (sample n g) :=
    denseTest_dense.induction_on (p := fun g => action m (sample n g) = action ν (sample n g))
      g (isClosed_eq (action_continuous m n) (action_continuous ν n))
      (fun k => congrFun h (n,k))
  exact hn ▸ hall f.toContinuousMap

omit [T2Space X] in
lemma coords_zero (m : Space X) (n : ℕ) : coords m (n,0) = action m (bump n) := by
  have e : sample n (denseTest (X := X) 0) = bump n := by
    ext x
    change bump n x * (1:ℝ) = _
    rw [mul_one]
  exact congrArg (action m) e

theorem coords_bounded {m : ℕ → Space X} {u : ℕ × ℕ → ℝ}
    (ht : Tendsto (coords ∘ m) atTop (𝓝 u)) : IsCompact (closure (Set.range m)) := by
  apply eval_compact
  intro f
  obtain ⟨n,hn⟩ := (CompactExhaustion.choice X).exists_superset_of_isCompact f.hasCompactSupport
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport f) from f.hasCompactSupport).exists_bound_of_continuousOn
    f.continuous.continuousOn
  obtain ⟨B,_,hB⟩ := (tendsto_pi_nhds.mp ht (n,0)).cauchySeq.isBounded_range.exists_pos_norm_le
  refine ⟨|C| * B,?_⟩
  rintro _ ⟨i,rfl⟩
  have h : ∀ x, |f x| ≤ |C| * bump n x := by
    intro x
    by_cases hx : x ∈ tsupport f
    · rw [bump_one n x (hn hx),mul_one]
      exact (hC x hx).trans (le_abs_self _)
    have hf : f x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
    rw [hf,abs_zero]
    exact mul_nonneg (abs_nonneg _) (bump_pos n x)
  refine (abs_action (m i) _ _ _ h).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C))
  rw [← coords_zero]
  exact (le_abs_self _).trans (hB _ (Set.mem_range_self i))

theorem coords_closed : IsClosedEmbedding (coords (X := X)) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap coords_continuous coords_injective ?_
  intro s hs
  apply isClosed_of_closure_subset
  intro u hu
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hu
  choose m hm he using hv
  have h : Tendsto (coords ∘ m) atTop (𝓝 u) := (show coords ∘ m = v from funext he).symm ▸ ht
  have hK := (coords_bounded h).image coords_continuous
  have hy : u ∈ coords '' closure (Set.range m) := hK.isClosed.mem_of_tendsto h
    (.of_forall fun i => mem_image_of_mem _ (subset_closure (Set.mem_range_self i)))
  exact image_mono (closure_minimal (Set.range_subset_iff.mpr hm) hs) hy

theorem vague_polish : PolishSpace (Space X) := coords_closed.polishSpace

theorem tendsto_iff {ι : Type} {l : Filter ι} {m : ι → Space X} {μ : Space X} :
    Tendsto m l (𝓝 μ) ↔ ∀ F : X → ℝ, Continuous F → HasCompactSupport F →
      Tendsto (fun i => ∫ z, F z ∂(m i).μ) l (𝓝 (∫ z, F z ∂μ.μ)) := by
  rw [eval_embedding.tendsto_nhds_iff,tendsto_pi_nhds]
  exact ⟨fun h F hf hk => h ⟨⟨F,hf⟩,hk⟩,fun h f => h f f.continuous f.hasCompactSupport⟩

end
end BLBC.Sweep.Local.Radons
