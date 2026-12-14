import Manuscript.Reduction
import Manuscript.Exclusion
import Manuscript.CompactColumns
import Manuscript.Rotation
import Paper.Inputs
import Paper.Groups
import Paper.Overlap
import Proof.Squares
import Proof.Ergodic
import Proof.Area
import Proof.Chart
import Proof.Region
import Proof.Field
import Proof.Slopes
import Paper.Extra.Directions

/-! Assemble the submitted lemmas with the existing proofs of their
callers. Only theorems of definitionally equal types can be exchanged.
The kernel checks each new theorem. -/
namespace BLBC.Sweep.Paper
open MeasureTheory
open scoped NNReal

theorem ranks {P : Finset Pt} (hn : 2 ≤ P.card) (f : ℝ → ℝ)
    {K C : ℝ} (hK : 0 ≤ K)
    (hf : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, |f a-f b| ≤ K*|a-b|)
    (hb : ∀ a ∈ Set.Icc (0:ℝ) 1, |f a| ≤ C)
    {x y : Pt} (hx : x ∈ zonogon P) (hy : y ∈ zonogon P) :
    |potential P f x - potential P f y| ≤ (C + 2*K) * dist x y :=
  rank_bound hK hf hb hn hx hy

theorem coords {P : Finset Pt} (hi : Set.InjOn Prod.fst (P : Set Pt))
    (hs : ∀ p ∈ P, p ∈ square)
    (hn : 2 ≤ P.card) (f : ℝ → ℝ)
    {K C : ℝ} (hK : 0 ≤ K)
    (hf : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, |f a-f b| ≤ K*|a-b|)
    (hb : ∀ a ∈ Set.Icc (0:ℝ) 1, |f a| ≤ C)
    {x y : Pt} (hx : x ∈ Second.polygon P) (hy : y ∈ Second.polygon P) :
    |Second.potential P f x - Second.potential P f y| ≤ (C + 2*K) * dist x y :=
  abscissa_bound hK hf hb hi hs hn hx hy

variable {P : Measure Pt} {T : Measure Triple} {B L : ℝ≥0}
theorem columns [IsFiniteMeasure P] [NullSingletonClass (rho P)]
    (hr : Rectangles P) (ho : ∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1)
    (hgap : (∫ p, p.2 - p.1 ∂P) = 1) (ht : ∀ᵐ t ∂T, TripleOrder t)
    (hle : T.map outerRanks ≤ P) (h0 : P ≤ B • T.map outerRanks)
    (h1 : T.map leftRanks ≤ L • P) (h2 : T.map rightRanks ≤ L • P) :
    ∃ x z y, ColumnRanks P x z y := by
  have : IsFiniteMeasure T := by
    constructor
    have h := hle Set.univ
    rw [Measure.map_apply outer_meas MeasurableSet.univ, Set.preimage_univ] at h
    exact h.trans_lt (measure_lt_top _ _)
  exact Cone.choose_columns hr ho hgap ht hle h0 h1 h2

end BLBC.Sweep.Paper

namespace BLBC.AsWritten

/-- Equation (2.3). Split at p in a single generic projection. Each
open half-plane is a convex restriction to which Lemma 2.2 applies. -/
theorem both_sides {L t Δ B₀ : ℕ} (hB₀ : ThmBound L t Δ B₀) (hB₀pos : 0 < B₀)
    {P : Finset Pt} {Del : SimpleGraph Pt} (hadm : Admissible L t Δ P Del) {p : Pt}
    (hp : p ∈ P) :
    ∃ Hd ⊆ P.erase p, (∀ q ∈ Hd, ¬ Visible P p q) ∧ (P.card - 1) / B₀ ≤ Hd.card + 2 * Δ + 1 := by
  classical
  obtain ⟨hL, hD, hno⟩ := hadm
  obtain ⟨s,hg⟩ := Manuscript.generic_projection P
  let X := fun q => (sh s q).1
  set D' := P.filter (fun q => X q ≤ X p) with hD'
  set Lf := P.filter (fun q => X q < X p) with hLf
  have hD'sub : D' ⊆ P := Finset.filter_subset _ _
  have hLfc : ConvexRestriction P Lf := by
    refine ⟨Finset.filter_subset _ _,{z | X z < X p},?_,fun z hz => ?_⟩
    · rw [convex_iff_forall_pos]
      intro x hx y hy a b ha hb hab
      change X x < X p at hx
      change X y < X p at hy
      change (sh s (a • x + b • y)).1 < X p
      rw [sh_comb]
      change a * X x + b * X y < X p
      linarith [comb_lt ha hb hab (neg_lt_neg hx) (neg_le_neg hy.le)]
    · simp [hLf,hz]
  have hRc : ConvexRestriction P (P \ D') := by
    refine ⟨Finset.sdiff_subset,{z | X p < X z},?_,fun z hz => ?_⟩
    · rw [convex_iff_forall_pos]
      intro x hx y hy a b ha hb hab
      change X p < X x at hx
      change X p < X y at hy
      change X p < (sh s (a • x + b • y)).1
      rw [sh_comb]
      exact comb_lt ha hb hab hx hy.le
    · simp [hD',hz]
  have hpLf : p ∉ Lf := fun h => lt_irrefl _ (Finset.mem_filter.1 h).2
  have hpR : p ∉ P \ D' := fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_filter.2 ⟨hp, le_rfl⟩)
  have hD'eq : D' = insert p Lf := by
    ext q
    simp only [hD', hLf, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hle⟩
      rcases eq_or_lt_of_le hle with h | h
      · exact Or.inl (hg hq hp h)
      · exact Or.inr ⟨hq, h⟩
    · rintro (rfl | ⟨hq, h⟩)
      · exact ⟨hp, le_rfl⟩
      · exact ⟨hq, h.le⟩
  have hcard : Lf.card + (P \ D').card = P.card - 1 := by
    rw [Finset.card_sdiff_of_subset hD'sub, hD'eq, Finset.card_insert_of_notMem hpLf]
    have : Lf.card + 1 ≤ P.card := by
      rw [← Finset.card_insert_of_notMem hpLf, ← hD'eq]
      exact Finset.card_le_card hD'sub
    omega
  obtain ⟨H₁, hH₁, hH₁vis, hH₁card⟩ := Manuscript.anchor hB₀ hL hD hno hp hLfc.blockerClosed hpLf
  obtain ⟨H₂, hH₂, hH₂vis, hH₂card⟩ := Manuscript.anchor hB₀ hL hD hno hp hRc.blockerClosed hpR
  have hdisj : Disjoint H₁ H₂ := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have h1 := (Finset.mem_filter.1 (hH₁ hq1)).2
    have h2 := (Finset.mem_sdiff.1 (hH₂ hq2)).2
    exact h2 (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (hH₁ hq1)).1, h1.le⟩)
  refine ⟨H₁ ∪ H₂, ?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · exact Finset.mem_erase.2 ⟨fun h => hpLf (h ▸ hH₁ hq), (Finset.mem_filter.1 (hH₁ hq)).1⟩
    · exact Finset.mem_erase.2 ⟨fun h => hpR (h ▸ hH₂ hq), (Finset.mem_sdiff.1 (hH₂ hq)).1⟩
  · intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · exact hH₁vis q hq
    · exact hH₂vis q hq
  · rw [Finset.card_union_of_disjoint hdisj]
    have := add_div_le_div_add_div_add_one Lf.card (P \ D').card B₀ hB₀pos
    rw [hcard] at this
    omega

end BLBC.AsWritten

namespace BLBC.Sweep.Layers.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
open Local Second
noncomputable section

/- Pages 28 and 29. Restrict to actual Euclidean disks. On a
continuity set for the endpoint law, count both endpoints of every
marked pair, including all multiplicities. -/
section Disks
open BLBC.Sweep.Layers.Paper
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 2300000
variable {ξ : Measure ℝ} {ω : Process} {φ : ℕ → ℕ} {ν : Measure Details}
  [IsFiniteMeasure ν] {l r : ℝ} {E : Set Pt} {V : Set EndMark}

def euclid : Pt ≃ₜ WithLp 2 Pt :=
  (BLBC.Sweep.Manuscript.Euclidean.E.toContinuousLinearEquiv).toHomeomorph

def disk (z : Pt) (r : ℝ) : Set Pt := euclid ⁻¹' ball (euclid z) r

structure Window (E : Set Pt) : Prop where
  open_set : IsOpen E
  compact : IsCompact (closure E)
  null : volume (frontier E) = 0
  positive : 0 < volume E

lemma small_disk {z : Pt} (ho : IsOpen E) (he : z ∈ E) :
    ∃ r : ℝ, 0 < r ∧ disk z r ⊆ E ∧ Window (disk z r) := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp (ho.preimage euclid.symm.continuous)
    (euclid z) (by simpa using he)
  obtain ⟨r,hr,hb⟩ := Local.AsWritten.good_radius
    (volume.map euclid) (euclid z) hδ
  have hop : IsOpen (disk z r) := isOpen_ball.preimage euclid.continuous
  refine ⟨r,hr.1,fun p hp => ?_,hop,?_,?_,hop.measure_pos _ ⟨z,show euclid z ∈ ball (euclid z) r from mem_ball_self hr.1⟩⟩
  · simpa using hsub (ball_subset_ball hr.2.le (show euclid p ∈ ball (euclid z) r from hp))
  · have hc := (isCompact_closedBall (euclid z) r).image euclid.symm.continuous
    apply hc.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hc.isClosed
    exact fun p hp => ⟨euclid p,ball_subset_closedBall hp,euclid.symm_apply_apply p⟩
  · rw [Measure.map_apply euclid.continuous.measurable isClosed_frontier.measurableSet] at hb
    exact measure_mono_null (euclid.continuous.frontier_preimage_subset _) hb

def readEnd (e : Bool) := unpack ∘ takeMark e

lemma readEnd_meas (e) : Measurable (readEnd e) :=
  unpack_meas.comp (takeMark_cont e).measurable

omit [IsFiniteMeasure ν] in
lemma mark_boundary (hg : ∀ᵐ d ∂ν, Good ξ d) (hb : endpointLaw ν (frontier V) = 0)
    (e : Bool) : ν (frontier (readEnd e ⁻¹' V)) = 0 := by
  have hm : ∀ᵐ d ∂ν, readEnd e d ∉ frontier V := by
    have h := (endpoints_ae isClosed_frontier.measurableSet.compl).mp
      (measure_eq_zero_iff_ae_notMem.mp hb)
    cases e
    · exact h.mono fun _ t => t.1
    · exact h.mono fun _ t => t.2
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hg,hm] with d hd hn hf
  have hc : ContinuousAt (readEnd e) d :=
    (unpack_cont (good_endpoint hd e).1).tendsto.comp ((takeMark_cont e).tendsto d)
  apply hn
  exact ⟨closure_mono (Set.image_preimage_subset _ _) (mem_closure_image hc hf.1),
    fun hi => hf.2 (mem_interior_iff_mem_nhds.mpr (hc (mem_interior_iff_mem_nhds.mp hi)))⟩

def counts (η : Measure Marked) (E : Set Pt) (V : Set EndMark) :=
  η (E ×ˢ (readEnd false ⁻¹' V)) + η (E ×ˢ (readEnd true ⁻¹' V))

lemma window_limit (hw : validLists ω) (ha : OnPlane ω φ ν) (hE : Window E)
    {U : Set Details} (hb : ν (frontier U) = 0) :
    Tendsto (fun k => scaled ω (φ k).factorial (E ×ˢ U)) atTop (𝓝 (volume E * ν U)) := by
  let : ∀ k, IsLocallyFiniteMeasure (scaled ω (φ k).factorial) :=
    fun k => scaled_local hw (Nat.factorial_pos _)
  have hc : IsCompact (closure (E ×ˢ U)) := by
    rw [closure_prod_eq]
    exact hE.compact.prod isClosed_closure.isCompact
  have hn : (volume.prod ν) (frontier (E ×ˢ U)) = 0 := by
    rw [frontier_prod_eq]
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod,hb,mul_zero]
    · rw [Measure.prod_prod,hE.null,zero_mul]
  have ht := Local.AsWritten.vague_continuity_set
    (ν := fun k => scaled ω (φ k).factorial) (μ := volume.prod ν) ha hc hn
  rwa [Measure.prod_prod] at ht

theorem endpoint_counts (hw : validLists ω) (ha : OnPlane ω φ ν) (hE : Window E)
    (hg : ∀ᵐ d ∂ν, Good ξ d) (hv : MeasurableSet V)
    (hb : endpointLaw ν (frontier V) = 0) :
    Tendsto (fun k => counts (scaled ω (φ k).factorial) E V) atTop
      (𝓝 (volume E * endpointLaw ν V)) := by
  have hm : endpointLaw ν V = ν (readEnd false ⁻¹' V) + ν (readEnd true ⁻¹' V) := by
    rw [endpointLaw,add_apply,Measure.map_apply (unpack_meas.comp measurable_fst) hv,
      Measure.map_apply (unpack_meas.comp measurable_snd.fst) hv]
    rfl
  rw [hm,mul_add]
  exact (window_limit hw ha hE (mark_boundary hg hb false)).add
    (window_limit hw ha hE (mark_boundary hg hb true))

lemma find_endpoint {ω : Process} {V : Set Details} (hE : IsOpen E) (hV : MeasurableSet V) (R : ℕ)
    (h : scaled ω R (E ×ˢ V) ≠ 0) :
    ∃ h k, ω ∈ occupied h k ∧ (R:ℝ)⁻¹ • (atSlot ω h k).1 ∈ E ∧ (atSlot ω h k).2 ∈ V := by
  have hm := hE.measurableSet.prod hV
  by_contra hn
  apply h
  rw [scaled,smul_apply,smul_eq_mul,Measure.map_apply (shrink_cont R).measurable hm,counting,
    Measure.sum_apply_of_countable]
  refine mul_eq_zero_of_right _ ?_
  apply tsum_eq_zero_iff.mpr
  intro a
  rw [Measure.sum_apply_of_countable]
  apply tsum_eq_zero_iff.mpr
  intro k
  by_cases ho : ω ∈ occupied a k
  · have h' : atSlot ω a k ∉ shrink R ⁻¹' (E ×ˢ V) :=
      fun he => hn ⟨a,k,ho,he⟩
    rw [contribution,ite_eq_left ho,Measure.dirac_apply' _ ((shrink_cont R).measurable hm),
      indicator_of_notMem h']
  · rw [contribution,ite_eq_right ho]
    rfl


theorem endpoint_hit (hw : validLists ω) (ha : OnPlane ω φ ν) (hE : Window E)
    (hg : ∀ᵐ d ∂ν, Good ξ d) {d : EndMark} (hd : d ∈ (endpointLaw ν).support)
    (ho : IsOpen V) (hv : d ∈ V) :
    ∀ᶠ j in atTop, ∃ h t e, ω ∈ occupied h t ∧
      ((φ j).factorial:ℝ)⁻¹ • (atSlot ω h t).1 ∈ E ∧ readEnd e (atSlot ω h t).2 ∈ V := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp ho d hv
  obtain ⟨r,hr,hb⟩ := Local.AsWritten.good_radius (endpointLaw ν) d hδ
  have hpos : 0 < endpointLaw ν (ball d r) :=
    (Measure.mem_support_iff_forall d).mp hd _ (ball_mem_nhds _ hr.1)
  have lim := endpoint_counts hw ha hE hg measurableSet_ball hb
  filter_upwards [lim.eventually_const_lt (pos_iff_ne_zero.mpr (mul_ne_zero hE.positive.ne' hpos.ne'))] with j hj
  have hh : ∃ e, scaled ω (φ j).factorial (E ×ˢ (readEnd e ⁻¹' ball d r)) ≠ 0 := by
    by_contra! h
    rw [counts,h false,h true,zero_add] at hj
    exact lt_irrefl _ hj
  obtain ⟨e,he⟩ := hh
  obtain ⟨g,t,hg',h₁,h₂⟩ := find_endpoint hE.open_set
    (measurableSet_ball.preimage (readEnd_meas e)) _ he
  exact ⟨g,t,e,hg',h₁,hsub (ball_subset_ball hr.2.le h₂)⟩

variable [IsProbabilityMeasure ξ] [NullSingletonClass ξ]

theorem disk_regions (s : Scene ξ ω φ) (h : rich ξ l r) (d : Bool) :
    ∃ ρ : ℝ, 0 < ρ ∧
      Window (disk (verticalMove ξ (if d then 1/2 else -1/2)) ρ) ∧
      ∀ᶠ k in atTop, Correct s l r d (disk (verticalMove ξ (if d then 1/2 else -1/2)) ρ) k := by
  let c : ℝ := if d then 1/2 else -1/2
  let a : ℝ := if d then 0 else -1
  let b : ℝ := if d then 1 else 0
  obtain ⟨E,hE,hE',he⟩ := s.place_zone h (a := -1) (b := 1) (c := c)
    (by unfold c; split <;> norm_num) (by unfold c; split <;> norm_num)
  obtain ⟨F,hF,hF',hf⟩ := s.place_zone h (a := a) (b := b) (c := c)
    (by unfold a c; split <;> norm_num) (by unfold b c; split <;> norm_num)
  obtain ⟨ρ,hρ,hsub,hwin⟩ := small_disk (hE.inter hF) (show verticalMove ξ c ∈ E ∩ F from ⟨hE',hF'⟩)
  refine ⟨ρ,hρ,hwin,?_⟩
  filter_upwards [he,hf] with k hk hk'
  filter_upwards [hk,hk'] with n hn hn' p hp hp' i hi hx
  have hp' := hsub hp'
  obtain ⟨hi₁,hi₂,hi₃⟩ := mem_pairs.mp hp
  have hj := at_join (increasing (s.inj n) _ hi₁ _ hi₂ hi₃)
  have h₁ := hn p hp'.1 _ hx
  have h₂ := hn' p hp'.2 _ hx
  have heq : lineHeight (joinLine p.1 p.2).swap i.1 = i.2 := by
    rcases hi with rfl|rfl
    · exact hj.1
    · exact hj.2
  rw [heq] at h₁ h₂
  refine ⟨strip_mem.mpr ⟨?_,hx,h₁⟩,?_⟩
  · rcases hi with rfl|rfl
    · exact hi₁
    · exact hi₂
  · cases d <;> simp only [orient,a,b,Bool.false_eq_true,ite_true,ite_false,s.middle_slice,
      offsetY,neg_pos,sub_pos,sub_neg] at h₂ ⊢
    · exact h₂.2
    · exact h₂.1


variable {s : Scene ξ ω φ}

omit [IsProbabilityMeasure ξ] [NullSingletonClass ξ] in
lemma support_sign {b : Bool} {d : EndMark} {z : ℕ → Pt3} {a : Pt3}
    {j : ℕ → ℕ} (hj : StrictMono j) (ha : OnPlane ω φ ν)
    (hg : ∀ᵐ e ∂ν, Good ξ e) (hE : Window E)
    (hz : ∀ k, Separates s l r (j k) (z k)) (ht : Tendsto z atTop (𝓝 a))
    (he : ∀ᶠ k in atTop, Correct s l r b E k)
    (hd : d ∈ (endpointLaw ν).support) (hx : d.1 ∈ Ioo l r) :
    0 ≤ orient b (signAt ξ ω a d) := by
  by_contra! hneg
  obtain ⟨U,V,hU,hu,hV,hv,hsub⟩ := negative_zone
    (g := id) (d := d) (a := a) continuousAt_id (sign_cont ξ ω b) hx hneg
  have hit := endpoint_hit s.valid ha hE hg hd hV hv
  obtain ⟨k,hc,hm,g,t,e,hgt,heg,hvg⟩ :=
    ((hj.tendsto_atTop.eventually he).and ((ht.eventually (hU.mem_nhds hu)).and
      (hj.tendsto_atTop.eventually hit))).exists
  have hh := hsub (show (z k,readEnd e (atSlot ω g t).2) ∈ U ×ˢ V from ⟨hm,hvg⟩)
  exact (not_lt_of_ge (sign_on_slot hE.open_set (hz k) hc hgt heg e hh.1)) hh.2

/- The ordinary subsequence of unit normals works in both disks and
for the endpoint law with multiplicities. -/
include s in
theorem both_signs (ha : OnPlane ω φ ν) (hg : ∀ᵐ d ∂ν, Good ξ d) (hr : rich ξ l r) :
    ∃ a ∈ normals, ∀ d ∈ (endpointLaw ν).support, d.1 ∈ Ioo l r → signAt ξ ω a d = 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (s.scale_separator hr)
  choose f hf hs using fun n => hN (N+n) (Nat.le_add_right _ _)
  obtain ⟨a,ha',ψ,hψ,ht⟩ := normals_compact.tendsto_subseq (x := f) hf
  have hj : StrictMono (fun n => N + ψ n) := fun _ _ h' => Nat.add_lt_add_left (hψ h') N
  refine ⟨a,ha',fun d hd hx => ?_⟩
  have h (b : Bool) : 0 ≤ orient b (signAt ξ ω a d) := by
    obtain ⟨ρ,_,hw,hh⟩ := disk_regions s hr b
    exact support_sign (s := s) (b := b) hj ha hg hw (fun k => hs (ψ k)) ht hh hd hx
  exact le_antisymm (neg_nonneg.mp (h false)) (h true)

theorem equation_13_1 {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    {ω : Process} {φ : ℕ → ℕ} {ν : Measure Details} [IsFiniteMeasure ν] {l r : ℝ}
    (s : Scene ξ ω φ) (ha : OnPlane ω φ ν)
    (hp : pairCount ν = gapProduct ξ (intensityScale ξ)) (hg : ∀ᵐ d ∂ν, Good ξ d)
    (hr : rich ξ l r) :
    ∃ a ∈ normals, ∀ᵐ z ∂endpointLaw ν, z.1 ∈ Icc l r → signAt ξ ω a z = 0 := by
  obtain ⟨a,hn,he⟩ := both_signs (s := s) ha hg hr
  refine ⟨a,hn,?_⟩
  have h (x : ℝ) : ∀ᵐ z ∂endpointLaw ν, z.1 ≠ x :=
    (same_null s.unit_ae hp (measurableSet_singleton x).compl).mp (away ξ x)
  filter_upwards [Measure.support_mem_ae,h l,h r] with z hz h₁ h₂
  exact fun hx => he z hz ⟨lt_of_le_of_ne hx.1 (Ne.symm h₁),lt_of_le_of_ne hx.2 h₂⟩

end Disks

end
end BLBC.Sweep.Layers.AsWritten

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
open Lean in
run_cmd do
  let env ← getEnv
  let mut localNames : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless [`BLBC,`Submission,`Manuscript,`Paper,`Proof].any (·.isPrefixOf m) do continue
    for c in data.constants do
      if c.isUnsafe || c.isAxiom then throwError "Unexpected declaration {c.name}"
      localNames := localNames.insert c.name
  -- Also traverse callers introduced above in this module, including
  -- the proof of (13.1) which uses the separator from the finite lift.
  for (n,c) in env.constants.map₂ do
    unless (`BLBC).isPrefixOf n do continue
    if c.isUnsafe || c.isPartial || c.isAxiom then throwError "Unexpected declaration {n}"
    localNames := localNames.insert n
  let updates : List (Name × Name) := [
    (`BLBC.Sweep.Spatial.block_limit,`BLBC.Sweep.Spatial.AsWritten.block_limit),
    (`BLBC.Sweep.test_limit,`BLBC.Sweep.AsWritten.test_limit),
    (`BLBC.Sweep.Stage.Valid.horiz_strict,`BLBC.Sweep.AsWritten.horiz_strict),
    (`BLBC.Sweep.Stage.Valid.vert_strict,`BLBC.Sweep.AsWritten.vert_strict),
    (`BLBC.Sweep.Stage.Valid.horiz_mem,`BLBC.Sweep.AsWritten.horiz_mem),
    (`BLBC.Sweep.potential_lipschitz,`BLBC.Sweep.Paper.ranks),
    (`BLBC.Submission.lemma_3_2,`BLBC.Manuscript.Reduction.lemma_3_2),
    (`BLBC.Sweep.Local.local_formulas,`BLBC.Sweep.Local.Paper.local_formulas),
    (`BLBC.Sweep.lemma_5_2,`BLBC.Sweep.Paper.ranks_diffuse),
    (`BLBC.Sweep.Jacobian.weak,`BLBC.Sweep.Jacobian.Paper.weak),
    (`BLBC.Sweep.no_first_atom,`BLBC.Sweep.Manuscript.Atoms.no_first_atom),
    (`BLBC.many_hidden_partners,`BLBC.AsWritten.both_sides),
    (`BLBC.anchor,`BLBC.Manuscript.anchor),
    (`BLBC.submitted_bounded_of_rigid_windows,`BLBC.Manuscript.bounded_of_rigid_windows),
    (`BLBC.Sweep.lemma_4_1,`BLBC.Sweep.Paper.rank_comparison),
    (`BLBC.Sweep.lemma_5_1,`BLBC.Sweep.Paper.lemma_6_1),
    (`BLBC.ThreeCol.three_columns,`BLBC.Manuscript.Columns.three_columns),
    (`BLBC.Sweep.choose_columns,`BLBC.Sweep.Paper.columns),
    (`BLBC.Sweep.Layers.Paper.equation_13_1,`BLBC.Sweep.Layers.AsWritten.equation_13_1),
    (`BLBC.Sweep.Layers.Scene.scale_separator,`BLBC.Sweep.Layers.AsWritten.scale_separator),
    (`BLBC.Sweep.Layers.lift_of_segments,`BLBC.Sweep.Layers.Paper.lift_of_segments),
    (`BLBC.Sweep.Layers.component_line,`BLBC.Sweep.Layers.Paper.component_line)]
  let mut replace : NameMap Name := {}
  for (a,b) in updates do
    let some (.thmInfo u) := env.find? a | throwError "No theorem {a}"
    let some (.thmInfo v) := env.find? b | throwError "No theorem {b}"
    unless ← Elab.Command.liftTermElabM (Meta.isDefEq u.type v.type) do
      throwError "Mismatched propositions at {a} and {b}"
    replace := replace.insert a b
  let roots := [`BLBC.submitted_lemma_3_3,`BLBC.Sweep.Layers.AsWritten.proposition_12_1]
  let mut todo := roots.toArray.map fun n => (n,false)
  let mut sorted := #[]
  let mut seen : NameSet := {}
  while let some (a,done) := todo.back? do
    todo := todo.pop
    if done then
      sorted := sorted.push a
      continue
    if seen.contains a then continue
    seen := seen.insert a
    let n := (replace.find? a).getD a
    let some c := env.find? n | throwError "Missing {n}"
    todo := todo.push (a,true)
    for d in c.getUsedConstantsAsSet do
      if localNames.contains d then todo := todo.push (d,false)
  for a in sorted do
    let n := (replace.find? a).getD a
    let some c := env.find? n | throwError "Missing {n}"
    let .thmInfo t := c | continue
    let value := t.value.replace fun e => do
      let .const b us := e | none
      let b' ← replace.find? b
      return mkConst b' us
    if value == t.value then continue
    let dest := `Submitted ++ n
    let info := { t with name := dest, value := value, all := [dest] }
    Elab.Command.liftCoreM <| addDecl (.thmDecl info)
    replace := replace.insert a dest
  for (n,_) in updates do
    if !seen.contains n then throwError "Unreached replacement at {n}"
