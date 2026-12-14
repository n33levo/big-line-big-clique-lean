import Proof.Intensity
import Proof.Graph
import Paper.Euclidean

/-! Proposition 12.1. The same sequence supplies the spatial and
marked empirical limits, the local process and the exclusion in §8. -/
namespace BLBC.Sweep.Layers.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
open Local Second
open ProbabilityTheory
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

/- Pages 26–28. Realize all finite choices on a single ordinary
subsequence. Finite signatures include the true order before taking
limits. Its permutation therefore still works when abscissas coalesce. -/
section Restriction
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1800000
variable {ξ : Measure ℝ} {ω : Process} {φ : ℕ → ℕ} {s : Scene ξ ω φ}
  {l r : ℝ} {R : ℕ} {u v : Pt}

lemma extract_common {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {f : ℕ → X} {x : X} (h : Tendsto f along (𝓝 x))
    {p : ℕ → Prop} (hp : ∀ᶠ n in along, p n) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, p (a n)) ∧ Tendsto (f ∘ a) atTop (𝓝 x) := by
  let F := comap f (𝓝 x) ⊓ principal {n | p n}
  have hF : along ≤ F := le_inf (tendsto_iff_comap.mp h) (le_principal_iff.mpr hp)
  have hn : NeBot (F ⊓ Filter.map (id : ℕ → ℕ) atTop) :=
    Filter.NeBot.mono (inferInstance : NeBot along) (le_inf hF (by simpa using along_le))
  obtain ⟨a,ha,ht⟩ := subseq_tendsto_of_neBot hn
  have hh : Tendsto a atTop F := ht
  obtain ⟨hu,hv⟩ := tendsto_inf.mp hh
  have he : ∀ᶠ n in atTop, p (a n) := tendsto_principal.mp hv
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have hm : StrictMono (fun n : ℕ => N+n) := fun _ _ h' => Nat.add_lt_add_left h' N
  exact ⟨_,ha.comp hm,fun n => hN _ (Nat.le_add_right N n),
    (tendsto_comap_iff.mp hu).comp hm.tendsto_atTop⟩

def Fixed {I : Type} (p : ℕ → I → Prop) (n : ℕ) :=
  ∀ i, p n i ↔ ∀ᶠ m in along, p m i

lemma stabilize {I : Type} [Finite I] (p : ℕ → I → Prop) :
    ∀ᶠ n in along, Fixed p n := by
  apply Filter.eventually_all.mpr
  intro i
  rcases either_along (fun n => p n i) with h|h
  · exact h.mono fun _ hn => ⟨fun _ => h,fun _ => hn⟩
  · exact h.mono fun _ hn => ⟨fun h' => (hn h').elim,fun he =>
      ((he.and h).exists.elim fun _ t => (t.2 t.1).elim)⟩

variable (w : Layer s l r R u v)

def betweenAt (n : ℕ) (t : Fin w.M × Fin w.M × Fin w.M) :=
  w.e t.2.2 n ∈ openSegment ℝ (w.e t.1 n) (w.e t.2.1 n)

structure Pattern (n : ℕ) : Prop where
  order : Fixed (fun m (t : Fin w.M × Fin w.M) => (w.e t.1 m).1 < (w.e t.2 m).1) n
  incidence : Fixed (fun m (t : Fin w.M × Fin w.M × Fin w.M) =>
    det2 (w.e t.2.1 m - w.e t.1 m) (w.e t.2.2 m - w.e t.1 m) = 0) n
  blockers : Fixed (betweenAt w) n
  deleted : Fixed (fun m (t : Fin w.M × Fin w.M) => (s.D m).Adj (w.e t.1 m) (w.e t.2 m)) n
  surviving : Fixed (fun m (t : Fin w.M × Fin w.M) => t.1 ≠ t.2 ∧
    Visible (s.P m) (w.e t.1 m) (w.e t.2 m) ∧ ¬(s.D m).Adj (w.e t.1 m) (w.e t.2 m)) n
  sides : Fixed (fun m i => offsetY (s.base m) (w.e i m) ≤ 0) n

theorem pattern_fixed : ∀ᶠ n in along, Pattern w n := by
  have a := stabilize (fun m (t : Fin w.M × Fin w.M) => (w.e t.1 m).1 < (w.e t.2 m).1)
  have b := stabilize (fun m (t : Fin w.M × Fin w.M × Fin w.M) =>
    det2 (w.e t.2.1 m - w.e t.1 m) (w.e t.2.2 m - w.e t.1 m) = 0)
  have c := stabilize (betweenAt w)
  have d := stabilize (fun m (t : Fin w.M × Fin w.M) => (s.D m).Adj (w.e t.1 m) (w.e t.2 m))
  have e := stabilize (fun m (t : Fin w.M × Fin w.M) => t.1 ≠ t.2 ∧
    Visible (s.P m) (w.e t.1 m) (w.e t.2 m) ∧ ¬(s.D m).Adj (w.e t.1 m) (w.e t.2 m))
  have f := stabilize (fun m i => offsetY (s.base m) (w.e i m) ≤ 0)
  filter_upwards [a,b,c,d,e,f] with n ha hb hc hd he hf
  exact ⟨ha,hb,hc,hd,he,hf⟩

def ratioAt (n : ℕ) (t : Fin w.M × Fin w.M × Fin w.M) : ℝ :=
  if h : betweenAt w n t then (mem_openSegment_iff'.mp h).choose else 0

lemma ratio_eq {n : ℕ} {t : Fin w.M × Fin w.M × Fin w.M} (h : betweenAt w n t) :
    0 < ratioAt w n t ∧ ratioAt w n t < 1 ∧
    w.e t.2.2 n = (1 - ratioAt w n t) • w.e t.1 n + ratioAt w n t • w.e t.2.1 n := by
  rw [ratioAt,dite_eq_left h]
  exact (mem_openSegment_iff'.mp h).choose_spec

lemma ratio_mem (n : ℕ) (t : Fin w.M × Fin w.M × Fin w.M) :
    ratioAt w n t ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : betweenAt w n t
  · exact ⟨(ratio_eq w h).1.le,(ratio_eq w h).2.1.le⟩
  simp [ratioAt,h]

lemma sorted_labels {a : ℕ → ℕ} (ha : ∀ n, Pattern w (a n))
    (hl : Labels (fun i => w.e i (a 0)) (s.layerSet l r R u v (a 0))) :
    ∃ σ : Equiv.Perm (Fin w.M), ∀ n, StrictMono (fun i => (w.e (σ i) (a n)).1) := by
  let X := fun i => (w.e i (a 0)).1
  have hi : Function.Injective X := by
    intro i j e
    apply hl.1
    exact s.inj _ (strip_mem.mp (hl.2.1 i)).1 (strip_mem.mp (hl.2.1 j)).1 e
  let z := Equiv.ofInjective X hi
  let : Fintype (Set.range X) := Fintype.ofEquiv (Fin w.M) z
  let g := Fintype.orderIsoFinOfCardEq (Set.range X)
    ((Fintype.card_congr z).symm.trans (Fintype.card_fin w.M))
  let σ := g.toEquiv.trans z.symm
  have hσ (i : Fin w.M) : X (σ i) = (g i).1 := congrArg Subtype.val (z.apply_symm_apply (g i))
  refine ⟨σ, fun n i j hij => ?_⟩
  apply ((ha n).order (σ i,σ j)).mpr
  apply ((ha 0).order (σ i,σ j)).mp
  change X (σ i) < X (σ j)
  rw [hσ,hσ]
  exact g.strictMono hij

/-- A single enumeration on every retained restriction, including ties
of limiting abscissas. The parameter on each original open segment has
a limit in the closed unit interval. -/
structure Selection (H : Layer.Height w) where
  a : ℕ → ℕ
  increasing : StrictMono a
  size : ∀ n, (s.layerSet l r R u v (a n)).card = w.M
  labels : ∀ n, Labels (fun i => w.e i (a n)) (s.layerSet l r R u v (a n))
  fixed : ∀ n, Pattern w (a n)
  σ : Equiv.Perm (Fin w.M)
  ordered : ∀ n, StrictMono (fun i => (w.e (σ i) (a n)).1)
  pos : ∀ n, 0 < H.den (a n)
  points : ∀ i, Tendsto (fun n => s.endpoint (a n) (w.e i (a n))) atTop (𝓝 (w.data i))
  heights : ∀ i, Tendsto
    (fun n => rescaleY (H.line (a n)) (H.den (a n)) (w.e i (a n))) atTop (𝓝 (H.val i))
  θ : (Fin w.M × Fin w.M × Fin w.M) → ℝ
  bounds : ∀ t, θ t ∈ Icc (0:ℝ) 1
  interpolation : ∀ t, Tendsto (fun n => ratioAt w (a n) t) atTop (𝓝 (θ t))
  chosen : ∀ t, Tendsto (fun n => ratioAt w n t) along (𝓝 (θ t))

theorem select_finite (H : Layer.Height w) : Nonempty (Selection w H) := by
  have chooseRatio (t : Fin w.M × Fin w.M × Fin w.M) :=
    compact_along isCompact_Icc
      (f := fun n => ratioAt w n t) (Eventually.of_forall fun n => ratio_mem w n t)
  choose θ hb ht using chooseRatio
  have h₁ := (tendsto_pi_nhds (f := fun n i => s.endpoint n (w.e i n))
    (g := w.data)).mpr w.conv
  have h₂ := (tendsto_pi_nhds
    (f := fun n i => rescaleY (H.line n) (H.den n) (w.e i n)) (g := H.val)).mpr H.lim
  have h₃ : Tendsto (ratioAt w) along (𝓝 θ) := tendsto_pi_nhds.mpr ht
  obtain ⟨a,ha,h,hu⟩ := extract_common (h₁.prodMk_nhds (h₂.prodMk_nhds h₃))
    (w.card.and (w.labels.and ((pattern_fixed w).and H.pos)))
  obtain ⟨σ,hσ⟩ := sorted_labels w (fun n => (h n).2.2.1) (h 0).2.1
  exact ⟨⟨a,ha,fun n => (h n).1,fun n => (h n).2.1,fun n => (h n).2.2.1,
    σ,hσ,fun n => (h n).2.2.2,tendsto_pi_nhds.mp hu.fst_nhds,
    tendsto_pi_nhds.mp hu.snd_nhds.fst_nhds,θ,hb,
    tendsto_pi_nhds.mp hu.snd_nhds.snd_nhds,ht⟩⟩

namespace Selection
variable {w} {H : Layer.Height w} (b : Selection w H)

lemma xs (i : Fin w.M) : Tendsto (fun n => (w.e i (b.a n)).1) atTop (𝓝 (w.x i)) :=
  (b.points i).fst_nhds

lemma ordered_limit {i j : Fin w.M} (h : b.σ.symm i ≤ b.σ.symm j) : w.x i ≤ w.x j := by
  apply le_of_tendsto_of_tendsto (b.xs i) (b.xs j)
  exact Eventually.of_forall fun n => by
    simpa only [Equiv.apply_symm_apply] using (b.ordered n).monotone h

lemma keep {m : ℕ} {t : Fin w.M × Fin w.M × Fin w.M} (h : betweenAt w (b.a m) t) :
    ∀ n, betweenAt w (b.a n) t := fun n =>
  ((b.fixed n).blockers t).mpr (((b.fixed m).blockers t).mp h)

variable [IsProbabilityMeasure ξ] [NullSingletonClass ξ]

include b in
lemma undeleted {n : ℕ} {i j : Fin w.M} (hne : w.x i ≠ w.x j) :
    ¬(s.D (b.a n)).Adj (w.e i (b.a n)) (w.e j (b.a n)) := by
  intro h
  obtain ⟨_,hd,hu⟩ := ((((b.fixed n).deleted (i,j)).mp h).and
    (w.no_edge_deleted i j hne)).exists
  exact hu hd

open Layer

lemma interpolate {m : ℕ} {i j k : Fin w.M}
    (hij : b.σ.symm i ≤ b.σ.symm j) (h : betweenAt w (b.a m) (i,j,k)) :
    Layer.projected H k ∈ segment ℝ (Layer.projected H i) (Layer.projected H j) ∧
      (w.x i ≠ w.x j → lifted H k ∈ openSegment ℝ (lifted H i) (lifted H j)) := by
  let t := (i,j,k)
  have ht := b.interpolation t
  have ht' : Tendsto (fun n => 1 - ratioAt w (b.a n) t) atTop (𝓝 (1-b.θ t)) :=
    tendsto_const_nhds.sub ht
  have he (n) : w.e k (b.a n) = (1 - ratioAt w (b.a n) t) • w.e i (b.a n) +
      ratioAt w (b.a n) t • w.e j (b.a n) := (ratio_eq w (b.keep h n)).2.2
  have hx : w.x k = (1-b.θ t)*w.x i + b.θ t*w.x j := by
    apply tendsto_nhds_unique_of_eventuallyEq (b.xs k)
      ((ht'.mul (b.xs i)).add (ht.mul (b.xs j)))
    exact Eventually.of_forall fun n => by dsimp only; rw [he n]; rfl
  have hh : H.val k = (1-b.θ t)*H.val i + b.θ t*H.val j := by
    apply tendsto_nhds_unique_of_eventuallyEq (b.heights k)
      ((ht'.mul (b.heights i)).add (ht.mul (b.heights j)))
    exact Eventually.of_forall fun n => by dsimp only; rw [he n,rescale_mix]
  constructor
  · rw [segment_eq_image]
    exact ⟨_,b.bounds t,(Prod.ext hx hh).symm⟩
  intro hne
  have hc := w.cross (lt_of_le_of_ne (b.ordered_limit hij) hne)
  have hb := ((b.fixed m).blockers t).mp h
  have hu := s.strict_blocker hc (((w.entry k).and hb).mono fun _ e => ⟨e.1.1,e.2⟩)
    (w.xlim i) (w.xlim j) (w.xlim k)
  have h₁ : 0 < b.θ t := (b.bounds t).1.lt_of_ne
    (fun e => hu.1.ne' (by simpa [← e] using hx))
  have h₂ : b.θ t < 1 := (b.bounds t).2.lt_of_ne
    (fun e => hu.2.ne (by simpa [e] using hx))
  have hv := s.velocity_lerp hc (((w.entry k).and hb).mono fun _ r => ⟨r.1.1,ratio_eq w r.2⟩)
    (b.chosen t) (w.vlim i) (w.vlim j) (w.vlim k)
  rw [openSegment_eq_image]
  exact ⟨_,⟨h₁,h₂⟩,(Prod.ext hx (Prod.ext hh hv)).symm⟩

lemma transfer {m : ℕ} {i j k : Fin w.M}
    (h : w.e k (b.a m) ∈ openSegment ℝ (w.e i (b.a m)) (w.e j (b.a m))) :
    Layer.projected H k ∈ segment ℝ (Layer.projected H i) (Layer.projected H j) ∧
      (w.x i ≠ w.x j → lifted H k ∈ openSegment ℝ (lifted H i) (lifted H j)) := by
  rcases le_total (b.σ.symm i) (b.σ.symm j) with h₁ | h₁
  · exact b.interpolate (m := m) (k := k) h₁ h
  rw [openSegment_symm] at h
  obtain ⟨h₂,h₃⟩ := b.interpolate (m := m) (k := k) h₁ h
  rw [segment_symm,openSegment_symm]
  exact ⟨h₂,fun hne => h₃ hne.symm⟩
end Selection

namespace Selection
variable {w} {H : Layer.Height w} (sel : Selection w H)

lemma lower_strict {i : Fin w.M} (hi : i ∈ w.lower) (m : ℕ) :
    offsetY (s.base (sel.a m)) (w.e i (sel.a m)) < 0 := by
  have he := ((sel.fixed m).sides i).mpr (w.lower_iff.mp hi)
  apply lt_of_le_of_ne he
  have hx := (strip_mem.mp ((sel.labels m).2.1 i)).1
  have h := carrier_avoids (s.P (sel.a m)) (s.q (sel.a m)) _ hx
  rw [X_true (s.inj _)] at h
  exact sub_ne_zero.mpr h

lemma upper_strict {i : Fin w.M} (hi : i ∈ w.upper) (m : ℕ) :
    0 < offsetY (s.base (sel.a m)) (w.e i (sel.a m)) := by
  apply lt_of_not_ge
  intro he
  exact (mem_sdiff.mp hi).2 (w.lower_iff.mpr (((sel.fixed m).sides i).mp he))

/- Use normalised coefficients at every finite stage, then take an
ordinary convergent subsequence on the unit sphere. -/
include sel in
theorem height_separator :
    ∃ z ∈ normals, (∀ i ∈ w.lower, valueAt z (w.x i) (H.val i) ≤ 0) ∧
      ∀ i ∈ w.upper, 0 ≤ valueAt z (w.x i) (H.val i) := by
  have finiteStage (m : ℕ) : ∃ z ∈ normals,
      (∀ i ∈ w.lower, valueAt z (w.e i (sel.a m)).1
        (rescaleY (H.line (sel.a m)) (H.den (sel.a m)) (w.e i (sel.a m))) ≤ 0) ∧
      ∀ i ∈ w.upper, 0 ≤ valueAt z (w.e i (sel.a m)).1
        (rescaleY (H.line (sel.a m)) (H.den (sel.a m)) (w.e i (sel.a m))) := by
    let n := sel.a m
    have hp : 0 < H.den n := sel.pos m
    obtain ⟨a,b,c,he,ha,hb⟩ := exists_unit_separator w.lower w.upper (fun i => (w.e i n).1)
      (fun i => rescaleY (H.line n) (H.den n) (w.e i n))
      ((H.line n).2-(s.base n).2) ((H.line n).1-(s.base n).1) (H.den n)
      (.inr (.inr hp.ne')) (fun i hi => by rw [middle_eq _ _ hp]; exact (sel.lower_strict hi m).le)
      (fun i hi => by rw [middle_eq _ _ hp]; exact (sel.upper_strict hi m).le)
    exact ⟨(a,b,c),he,ha,hb⟩
  choose f hf hs using finiteStage
  obtain ⟨z,hz,ψ,hψ,ht⟩ := normals_compact.tendsto_subseq (x := f) hf
  have hv (i) : Tendsto (fun n => valueAt (f (ψ n)) (w.e i (sel.a (ψ n))).1
      (rescaleY (H.line (sel.a (ψ n))) (H.den (sel.a (ψ n))) (w.e i (sel.a (ψ n))))) atTop
      (𝓝 (valueAt z (w.x i) (H.val i))) :=
    (ht.fst_nhds.add (ht.snd_nhds.fst_nhds.mul ((sel.xs i).comp hψ.tendsto_atTop))).add
      (ht.snd_nhds.snd_nhds.mul ((sel.heights i).comp hψ.tendsto_atTop))
  exact ⟨z,hz,fun i hi => le_of_tendsto (hv i)
    (Eventually.of_forall fun n => (hs (ψ n)).1 i hi),fun i hi =>
    ge_of_tendsto (hv i) (Eventually.of_forall fun n => (hs (ψ n)).2 i hi)⟩

variable [IsProbabilityMeasure ξ] [NullSingletonClass ξ]

/-- All surviving edges and all original blockers are retained on
the fixed finite label set. Every index on the subsequence works. -/
theorem lift (m : ℕ) :
    LiftHyp s.L s.t s.Δ s.B (s.P (sel.a m)) (s.D (sel.a m)) (s.layerSet l r R u v (sel.a m))
      (w.assign (sel.a m) w.x) (w.assign (sel.a m) H.val) (w.assign (sel.a m) w.speed) := by
  have hl := sel.labels m
  have he (f : Fin w.M → ℝ) (i) : w.assign (sel.a m) f (w.e i (sel.a m)) = f i :=
    hl.1.extend_apply f _ i
  have hc : BlockerClosed (s.P (sel.a m)) (s.layerSet l r R u v (sel.a m)) :=
    (strip_restriction _ _ _ _ _).blockerClosed
  apply lift_of_segments s.thm (s.adm (sel.a m)) hc
  · intro h
    apply H.span
    apply h.subset
    rintro _ ⟨i,rfl⟩
    exact ⟨w.e i (sel.a m),hl.2.1 i,by simp only [he]⟩
  · intro a ha b hb c hc' h
    have hmem := hc.2 a ha b hb c hc' h
    obtain ⟨i,rfl⟩ := hl.2.2 a ha
    obtain ⟨j,rfl⟩ := hl.2.2 b hb
    obtain ⟨k,rfl⟩ := hl.2.2 c hmem
    simp only [he]
    exact (sel.transfer (m := m) (i := i) (j := j) (k := k) h).1
  · intro a ha b hb
    obtain ⟨i,rfl⟩ := hl.2.2 a ha
    obtain ⟨j,rfl⟩ := hl.2.2 b hb
    simp only [he]
    exact fun hne => sel.undeleted (n := m) (i := i) (j := j) hne
  · intro a ha b hb hne c hc' h
    have hmem := hc.2 a ha b hb c hc' h
    obtain ⟨i,rfl⟩ := hl.2.2 a ha
    obtain ⟨j,rfl⟩ := hl.2.2 b hb
    obtain ⟨k,rfl⟩ := hl.2.2 c hmem
    simp only [he] at hne ⊢
    exact (sel.transfer (m := m) (i := i) (j := j) (k := k) h).2 hne

include sel in
theorem plane (hm : s.threshold ≤ w.M) :
    ∃ a b c : ℝ, ∀ i, w.speed i = a + b * w.x i + c * H.val i := by
  have h := sel.lift 0
  have hl := sel.labels 0
  have hc := sel.size 0
  obtain ⟨a,b,c,he⟩ := (lemma_3_1 s.pred s.L s.Δ s.B).choose_spec _ _ _ _ _ _ h (hc.symm ▸ hm)
  refine ⟨a,b,c,fun i => ?_⟩
  have he' := he _ (hl.2.1 i)
  simpa only [Layer.assign,hl.1.extend_apply] using he'

end Selection

variable {w}
theorem velocity_separator [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hm : s.threshold ≤ w.M) (hl : s.L < w.M) {i j : Fin w.M} (hij : w.x i < w.x j) :
    ∃ z ∈ normals, (∀ i ∈ w.lower, valueAt z (w.x i) (w.speed i) ≤ 0) ∧
      ∀ i ∈ w.upper, 0 ≤ valueAt z (w.x i) (w.speed i) := by
  obtain ⟨h⟩ := w.height_exists hl hij
  obtain ⟨sel⟩ := select_finite w h
  obtain ⟨a,b,c,hplane⟩ := sel.plane hm
  obtain ⟨z,hz,h₁,h₂⟩ := sel.height_separator
  obtain ⟨s,t,v,he,ha,hb⟩ := separator_xu w.lower w.upper w.x h.val w.speed z.1 z.2.1 z.2.2
    (normal_ne hz) h₁ h₂ a b c (fun i _ => hplane i)
  exact ⟨(s,t,v),he,ha,hb⟩


/-- For any prescribed m, choose m positive tests with successive
compact supports strictly inside the abscissa interval. -/
lemma separated_probes [IsProbabilityMeasure ξ] [NullSingletonClass ξ] (m : ℕ)
    (h : 0 < ξ (Ioo l r)) :
    ∃ f : Fin m → Probe,
      (∀ i, tsupport (⇑(probe (f i))) ⊆ Ioo l r ∧ 0 < strength ξ (f i)) ∧
      ∀ i j, i < j → ∀ x ∈ tsupport (⇑(probe (f i))),
        ∀ y ∈ tsupport (⇑(probe (f j))), x < y := by
  induction m generalizing l with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨a,ha,hs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h.ne'
      (ae_restrict_of_ae (nearby ξ))
    obtain ⟨q,hq,hp⟩ := positive_probe isOpen_Ioo (hs.1 l ha.1)
    obtain ⟨f,hf,hsep⟩ := ih (hs.2 r ha.2)
    refine ⟨Fin.cons q f,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact ⟨fun _ e => ⟨(hq e).1,(hq e).2.trans ha.2⟩,hp⟩
      | succ i =>
        rw [Fin.cons_succ]
        exact ⟨fun _ e => ⟨ha.1.trans ((hf i).1 e).1,((hf i).1 e).2⟩,(hf i).2⟩
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le i) hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero =>
          rw [Fin.cons_zero,Fin.cons_succ]
          exact fun _ hx _ hy => (hq hx).2.trans ((hf j).1 hy).1
        | succ i =>
          rw [Fin.cons_succ,Fin.cons_succ]
          exact hsep i j (Fin.succ_lt_succ_iff.mp hij)

variable [IsProbabilityMeasure ξ] [NullSingletonClass ξ] (s : Scene ξ ω φ)

/-- The choice of m precedes the scale R. Each compact support contains
a retained abscissa, even in the limit. -/
theorem many_abscissas (h : rich ξ l r) (m : ℕ) :
    ∀ᶠ k in atTop, ∀ w : Layer s l r (φ k).factorial (verticalMove ξ (-1)) (verticalMove ξ 1),
      ∃ g : Fin m → Fin w.M, StrictMono (w.x ∘ g) := by
  obtain ⟨f,hf,hsep⟩ := separated_probes m h.2.1
  let K := fun i => tsupport (⇑(probe (f i)))
  have hK (i) : IsCompact (K i) := isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport _) ((hf i).1.trans Ioo_subset_Icc_self)
  have he : ∀ᶠ k in atTop, ∀ i, ∀ᶠ n in along, ∃ p ∈ s.slab l r k n, p.1 ∈ K i := by
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [s.strip_growth (hf i).2 0] with k hk
    filter_upwards [hk] with n hn
    rw [add_zero] at hn
    exact retained (i := f i) (s.inj n) (carrier_avoids _ _) (Subset.refl _)
      ((hf i).1.trans Ioo_subset_Icc_self) hn
  filter_upwards [he] with k hk
  intro w
  have point (i : Fin m) : ∃ j, w.x j ∈ K i := by
    have hhit : ∀ᶠ n in along, ∃ j, (w.e j n).1 ∈ K i := by
      filter_upwards [hk i,w.labels] with n hr hl
      obtain ⟨p,hp,hx⟩ := hr
      obtain ⟨j,rfl⟩ := hl.2.2 p hp
      exact ⟨j,hx⟩
    obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hhit
    exact ⟨j,(hK i).isClosed.mem_of_tendsto (w.xlim j) hj⟩
  choose g hg using point
  exact ⟨g,fun i j hij => hsep i j hij _ (hg i) _ (hg j)⟩

theorem scale_separator (h : rich ξ l r) :
    ∀ᶠ k in atTop, ∃ z ∈ normals, Separates s l r k z := by
  let m := max s.threshold s.L + 2
  have hm : 2 ≤ m := by unfold m; omega
  filter_upwards [many_abscissas s h m] with k hk
  obtain ⟨w⟩ := layer_exists s l r (φ k).factorial (verticalMove ξ (-1)) (verticalMove ξ 1)
  obtain ⟨g,hg⟩ := hk w
  have hcard : m ≤ w.M := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g
      (Function.Injective.of_comp hg.injective)
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : w.x (g i) < w.x (g j) := hg (show i < j from by exact Nat.zero_lt_one)
  have hsize : s.threshold ≤ w.M ∧ s.L < w.M := by unfold m at hcard; omega
  obtain ⟨z,hz,h₁,h₂⟩ := velocity_separator (w := w) hsize.1 hsize.2 hij
  refine ⟨z,hz,fun b p y hp ht => ?_⟩
  obtain ⟨t,ht'⟩ := w.labeled (hp.mono fun _ h => h.1)
  have ey : w.data t = y := tendsto_nhds_unique_of_eventuallyEq (w.conv t) ht
    (ht'.mono fun n e => congrArg (s.endpoint n) e)
  rw [← ey]
  have h₃ : ∀ᶠ n in along, 0 < orient b (offsetY (s.base n) (w.e t n)) := by
    filter_upwards [ht',hp] with n h₄ h₅
    rw [h₄]; exact h₅.2
  cases b
  · simp only [orient,Bool.false_eq_true,ite_false,neg_pos] at h₃
    exact neg_nonneg.mpr (h₁ t (w.lower_iff.mpr (h₃.mono fun _ h => h.le)))
  · exact h₂ t (w.upper_iff.mpr h₃)

end Restriction

theorem proposition_12_1 {L t Δ : ℕ} (hp : Pred t) (hu : UnboundedNonrigid L t Δ) :
    ∃ (ξ : Measure ℝ) (κ : VelocityKernel),
      IsProbabilityMeasure ξ ∧ NullSingletonClass ξ ∧ (∀ᵐ u ∂ξ, u ∈ Icc (0:ℝ) 1) ∧
      IsMarkovKernel κ ∧ BLBC.Manuscript.Eq121 ξ κ ∧
      ∀ M, ¬ (∀ᵐ z ∂(ξ.prod unitVolume) ⊗ₘ κ, z.2 = asField M z.1) := by
  obtain ⟨B,A,D,w,ξ,ν,μ,hb,hB,ha,hw,hn,hs,hi,hξ,hd,hm,he,ht,_,_,hj,_,hg,hpos,_,hl,hQ⟩ :=
    BLBC.Sweep.Paper.second_sweep hp hu
  let κ := (μ : Measure Label).condKernel
  refine ⟨ξ,κ,hξ,hd,hm,inferInstance,?_,?_⟩
  · apply equation_12_1 hpos
    intro Q hc hv hconv hsub
    obtain ⟨δ,hδ,_,hin⟩ := (hQ Q hc hconv hsub).1
    obtain ⟨π,φ,hφ,hc',_,_,havg,_,hω⟩ :=
      Local.AsWritten.intensities hc hv hconv hsub hn hi hs hB hb ha hδ hin hj hm he ht hl
    have hh := good_component (π := π) (ξ := ξ) (by
      filter_upwards [hω] with ω h
      exact ⟨h.2.1,h.2.2.2.1⟩)
    refine triples_on_region hm hc' hc.measurableSet havg ?_ hc.measure_lt_top.ne
    filter_upwards [hω,hh] with ω h ho
    obtain ⟨hq,hval,_,hproper,_,hr,hfin,hplane,hpair,hcomp,_⟩ := h
    obtain ⟨s⟩ := scene_exists hp hB ha (fun n => (hw n).1) hi hs hn hm he ht hδ hin
      hsub hq hr hval hproper hφ hcomp
    exact ⟨hpair,component_line s hplane hpair ho⟩
  · unfold κ
    rw [hj]
    exact hg

end
end BLBC.Sweep.Layers.AsWritten
