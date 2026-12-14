import BLBC.Section6.Selection
import Mathlib.Order.Filter.Curry

/-!
# Strict affine cuts and the diagonal witnessing sequence
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset BoundedContinuousFunction Classical
noncomputable section

def lineHeight (l : Pt) (u : ℝ) := l.1*u + l.2
def belowCut (P : Finset Pt) (l : Pt) := P.filter fun k => k.2 < lineHeight l (X P k)
def avoids (P : Finset Pt) (l : Pt) := ∀ k ∈ P, k.2 ≠ lineHeight l (X P k)
def cutSum (P : Finset Pt) (l : Pt) (f : ℝ → ℝ) := ∑ k ∈ belowCut P l, f (R P k)

lemma realize_below (P : Finset Pt) (i j : Pt) :
    ∃ l, avoids P l ∧ belowCut P l = below P i j := by
  obtain ⟨a,b,h,h'⟩ := strict_cut P i j
  refine ⟨(a,b),?_,?_⟩
  · intro k hk e
    apply h k hk
    change k.2 = a * X P k + b at e
    unfold intercept
    linarith
  · rw [h',belowCut]
    apply filter_congr
    intro k _
    change k.2 < a * X P k + b ↔ k.2 - a * X P k < b
    constructor <;> intro h'' <;> linarith

theorem realize_cut (P : Finset Pt) (q : Pt) :
    ∃ l, avoids P l ∧ (2 ≤ P.card → q ∈ zonogon P →
      ∀ L, LineBound P L → ∀ f : ℝ →ᵇ ℝ,
        |potential P f q - cutSum P l f / P.card| ≤ L * ‖f‖ / P.card) := by
  by_cases h : 2 ≤ P.card ∧ q ∈ zonogon P
  · obtain ⟨i,j,hij⟩ := (tiling h.1 q).mp h.2
    obtain ⟨l,hl,he⟩ := realize_below P i j
    refine ⟨l,hl,?_⟩
    intro _ _ L hL f
    rw [cutSum,he]
    exact potential_mark hL hij _ (norm_nonneg _) (fun r _ => norm_coe_le_norm f r)
  · obtain ⟨l,hl,_⟩ := realize_below P 0 0
    exact ⟨l,hl,fun hn hq => (h ⟨hn,hq⟩).elim⟩

def cutAt (P : Finset Pt) (q : Pt) := (realize_cut P q).choose

lemma cutAt_avoids (P : Finset Pt) (q : Pt) : avoids P (cutAt P q) :=
  (realize_cut P q).choose_spec.1

variable {A : ℕ → Finset Pt} {L : ℕ} {q : Pt} {F : Pt → ℝ} {f : ℝ →ᵇ ℝ}

theorem cut_average (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hL : ∀ n, LineBound (A n) L) (hq : q ∈ Ω)
    (hl : ∀ S : Set Pt, IsCompact S → S ⊆ Ω →
      TendstoUniformlyOn (fun n => potential (A n) f) F atTop S) :
    Tendsto (fun n => cutSum (A n) (cutAt (A n) q) f / (A n).card) atTop (𝓝 (F q)) := by
  have hs : ({q} : Set Pt) ⊆ Ω := Set.singleton_subset_iff.mpr hq
  have hp := (hl {q} isCompact_singleton hs).tendsto_at (Set.mem_singleton q)
  have ht : Tendsto (fun n => L * ‖f‖ / (A n).card) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := half_pos hε
  filter_upwards [hn.eventually (eventually_ge_atTop 2),compact_inside isCompact_singleton hs hn,
    ht.eventually_lt_const he,(Metric.tendsto_nhds.mp hp _ he)] with n hcard hz hc hd
  have h := (realize_cut (A n) q).choose_spec.2 hcard (hz (Set.mem_singleton q)) L (hL n) f
  apply lt_of_le_of_lt (dist_triangle _ (potential (A n) f q) _)
  rw [dist_comm _ (potential (A n) f q),Real.dist_eq]
  exact (add_lt_add (h.trans_lt hc) hd).trans_eq (add_halves ε)

abbrev stages : Filter (ℝ × ℕ) := (𝓝[>] (0:ℝ)).curry atTop

lemma stages_ne : stages.NeBot := by
  constructor
  intro h
  have h' : ∀ᶠ _p in stages, False := by rw [h]; simp
  obtain ⟨_,ht⟩ := (eventually_curry_iff.mp h').exists
  exact ht.exists.choose_spec

lemma iterated_limit {g : ℝ × ℕ → ℝ} {h : ℝ → ℝ} {a : ℝ}
    (hh : Tendsto h (𝓝[>] 0) (𝓝 a))
    (hg : ∀ᶠ r in 𝓝[>] (0:ℝ), Tendsto (fun n => g (r,n)) atTop (𝓝 (h r))) :
    Tendsto g stages (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  apply eventually_curry_iff.mpr
  filter_upwards [hg,Metric.tendsto_nhds.mp hh _ (half_pos he)] with r hr ha
  filter_upwards [Metric.tendsto_nhds.mp hr _ (half_pos he)] with n hn
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hn ha).trans_eq (add_halves ε))

def cutGain (A : ℕ → Finset Pt) (q v : Pt) (f : ℝ → ℝ) (p : ℝ × ℕ) :=
  p.1⁻¹ * (cutSum (A p.2) (cutAt (A p.2) (q + p.1 • v)) f / (A p.2).card -
    cutSum (A p.2) (cutAt (A p.2) q) f / (A p.2).card)

lemma apply_partials (F : Pt → ℝ) (q v : Pt) : fderiv ℝ F q v = dot (partials F q) v := by
  have e : v = v.1 • ((1,0) : Pt) + v.2 • ((0,1) : Pt) := by ext <;> simp
  conv_lhs => rw [e,map_add,map_smul,map_smul]
  simp only [dot,partials,smul_eq_mul]
  ring

theorem cutGain_limit (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hL : ∀ n, LineBound (A n) L) (hq : q ∈ Ω)
    (hl : ∀ S : Set Pt, IsCompact S → S ⊆ Ω →
      TendstoUniformlyOn (fun n => potential (A n) f) F atTop S)
    (hd : DifferentiableAt ℝ F q) (v : Pt) :
    Tendsto (cutGain A q v f) stages (𝓝 (dot (partials F q) v)) := by
  rw [← apply_partials]
  apply iterated_limit (Jacobian.delta_limit hd v)
  have ht : Tendsto (fun t : ℝ => q + t • v) (𝓝[>] 0) (𝓝 q) := by
    simpa using (tendsto_const_nhds (x := q)).add
      ((nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) |> tendsto_id'.mpr |>.smul_const v)
  filter_upwards [ht.eventually (omega_open.mem_nhds hq)] with t h
  exact tendsto_const_nhds.mul ((cut_average hn hL h hl).sub (cut_average hn hL hq hl))

end
end BLBC.Sweep
