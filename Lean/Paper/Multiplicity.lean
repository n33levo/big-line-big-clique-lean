import Manuscript.LocalLimit

/-! Pages 19–20. Integer masses, with multiplicities, and finite support
on compacts. A null boundary gives eventual equality of counts. -/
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

variable {ω : Process} {r₀ : ℝ} {s : Set Marked}

lemma atom_lower (hw : validLists ω) {g : Grid} {k : ℕ} (hk : k < size ω g)
    (hs : atSlot ω g k ∈ s) : 1 ≤ counting ω s := by
  have h : Measure.dirac (atSlot ω g k) ≤ counting ω := by
    have h₁ := Measure.le_sum (contribution ω g) k
    rw [contribution,ite_eq_left ((hw g k).mpr hk)] at h₁
    exact h₁.trans (Measure.le_sum (fun i => Measure.sum (contribution ω i)) g)
  simpa [Measure.dirac_apply,hs] using h s

lemma integer_mass (hw : validLists ω) (hs : s ⊆ spatial r₀) :
    ∃ n : ℕ, counting ω s = n := by
  refine ⟨∑ g ∈ box r₀, ∑ k ∈ Finset.range (size ω g),
    if atSlot ω g k ∈ s then 1 else 0,?_⟩
  rw [count_on hw _ hs]
  simp [Measure.dirac_apply,Set.indicator]

def locations (ω : Process) (r₀ : ℝ) : Set Marked :=
  ⋃ g ∈ box r₀, atSlot ω g '' (↑(Finset.range (size ω g)) : Set ℕ)

lemma locations_finite (ω : Process) (r₀ : ℝ) : (locations ω r₀).Finite :=
  (box r₀).finite_toSet.biUnion fun _ _ => (finite_toSet _).image _

lemma support_subset (hw : validLists ω) (r₀ : ℝ) :
    (counting ω).support ∩ spatial r₀ ⊆ locations ω (r₀+1) := by
  rintro z ⟨hz,hz'⟩
  by_contra h
  have hp : spatial (r₀+1) ∈ 𝓝 z :=
    continuous_fst.norm.continuousAt.eventually
      (ge_mem_nhds (show ‖z.1‖ < r₀+1 from lt_of_le_of_lt hz' (lt_add_one _)))
  have hq := (locations_finite ω (r₀+1)).isClosed.isOpen_compl.mem_nhds h
  have hpos := (Measure.mem_support_iff_forall _).mp hz _ (inter_mem hp hq)
  rw [count_on hw (r₀+1) Set.inter_subset_left] at hpos
  apply (ne_of_gt hpos)
  apply Finset.sum_eq_zero
  intro g hg
  apply Finset.sum_eq_zero
  intro k hk
  have he : atSlot ω g k ∈ locations ω (r₀+1) :=
    mem_iUnion₂.mpr ⟨g,hg,k,hk,rfl⟩
  simp [Measure.dirac_apply,he]

theorem support_count (hw : validLists ω) {z : Marked} (hz : z ∈ (counting ω).support) :
    ∃ n : ℕ, 0 < n ∧ counting ω {z} = n := by
  obtain ⟨n,hn⟩ := integer_mass hw (r₀ := ‖z.1‖) (s := {z})
    (singleton_subset_iff.mpr (show ‖z.1‖ ≤ ‖z.1‖ from le_rfl))
  have he := support_subset hw ‖z.1‖ (show z ∈ _ from ⟨hz,show ‖z.1‖ ≤ ‖z.1‖ from le_rfl⟩)
  obtain ⟨g,_,k,hk,rfl⟩ := mem_iUnion₂.mp he
  have hm := atom_lower hw (mem_range.mp hk) (mem_singleton _)
  rw [hn] at hm
  exact ⟨n,by exact_mod_cast (show (0:ℝ≥0∞) < n from zero_lt_one.trans_le hm),hn⟩

theorem support_finite (hw : validLists ω) (hk : IsCompact s) :
    ((counting ω).support ∩ s).Finite := by
  obtain ⟨r,hr⟩ := hk.exists_bound_of_continuousOn continuous_fst.continuousOn
  exact (locations_finite ω _).subset fun z hz =>
    support_subset hw r ⟨hz.1,hr z hz.2⟩

lemma membership_stable {x : Marked} (hx : x ∉ frontier s)
    {u : ℕ → Marked} (hu : Tendsto u atTop (𝓝 x)) :
    ∀ᶠ n in atTop, u n ∈ s ↔ x ∈ s := by
  by_cases h : x ∈ s
  · exact (hu.eventually (mem_interior_iff_mem_nhds.mp
      ((mem_interior_iff_notMem_frontier h).mpr hx))).mono fun _ e => iff_of_true e h
  · rw [← frontier_compl] at hx
    have hi := (mem_interior_iff_notMem_frontier (show x ∈ sᶜ from h)).mpr hx
    exact (hu.eventually (mem_interior_iff_mem_nhds.mp hi)).mono fun _ e => iff_of_false e h

theorem continuity_count {q : ℕ → Pt}
    (ht : Tendsto (fun n => raw (A n) (D n) (v n) (q n)) atTop (𝓝 ω))
    (hw : validLists ω) (hs : s ⊆ spatial r₀) (hb : counting ω (frontier s) = 0) :
    ∀ᶠ n in atTop, counting (raw (A n) (D n) (v n) (q n)) s = counting ω s := by
  have hf : finiteLists ω := fun g => ⟨size ω g, fun h => (lt_irrefl _) ((hw _ _).mp h)⟩
  let u := fun n => raw (A n) (D n) (v n) (q n)
  have he (g : Grid) (k : ℕ) (hk : k ∈ Finset.range (size ω g)) :
      ∀ᶠ n in atTop, atSlot (u n) g k ∈ s ↔ atSlot ω g k ∈ s := by
    refine membership_stable ?_ (((atSlot_cont g k).tendsto _).comp ht)
    intro h
    have hm := atom_lower hw (mem_range.mp hk) h
    rw [hb] at hm
    exact not_le_of_gt zero_lt_one hm
  have hall := (eventually_all_finset (box r₀)).mpr fun g _ =>
    (size_stable ht hf g).and ((eventually_all_finset _).mpr (he g))
  filter_upwards [hall] with n hn
  rw [count_on (valid_raw _ _ _ _) _ hs,count_on hw _ hs]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [size_raw,(hn g hg).1]
  refine Finset.sum_congr rfl fun k hk => ?_
  change Measure.dirac (atSlot (u n) g k) s = _
  simp [Measure.dirac_apply,Set.indicator,(hn g hg).2 k hk]

end
end BLBC.Sweep.Local.Paper
