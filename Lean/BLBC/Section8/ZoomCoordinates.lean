import BLBC.Section8.Bracket

/-!
# The two exact coordinate potentials determine the linear limits
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


def axis (b : Bool) : Test := .inr (.inl b)
def select (b : Bool) (x : Pt) := if b then x.2 else x.1

variable {P : Finset Pt} {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {ω : Process} {Q : Set Pt} {δ : ℝ} {G : Test → Pt}
  {φ : ℕ → ℕ} {ν : Measure Details}

lemma coordinates_ext (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square)
    (hn : 2 ≤ P.card) (b : Bool) {x : Pt} (h : x ∈ Second.polygon P) :
    extension P (axis b) x = select b x := by
  rw [extension,← (extension_exists P (axis b)).choose_spec.2 hx hs hn h]
  obtain ⟨i,j,c,hc,rfl⟩ := (Second.tiling hx hn _).mp h
  rw [Second.potential_eq hx hc]
  cases b
  · simp [test,axis,augment,coord,select,weighted,Second.point]
  · change (∑ k ∈ P, c k * clip k.1) / (P.card:ℝ) = (∑ k ∈ P, c k * k.1) / (P.card:ℝ)
    exact congrArg (· / (P.card:ℝ)) (sum_congr rfl fun k hk => by rw [clip_eq (hs _ hk).1])

lemma coordinates_raw (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ p ∈ P, p ∈ square)
    (hn : 2 ≤ P.card) (b : Bool) {q x : Pt} (hq : q ∈ Second.polygon P)
    (h : atOffset P.card q x ∈ Second.polygon P) :
    (signals P q (axis b)).val x = select b x := by
  have hn' : 0 < P.card := by omega
  change (P.card:ℝ) * (extension P (axis b) (atOffset P.card q x) -
    extension P (axis b) q) = _
  rw [coordinates_ext hx hs hn b h,coordinates_ext hx hs hn b hq]
  cases b <;> simp [select,atOffset] <;> field_simp

theorem coordinates_local (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square)
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hd : 0 < δ)
    (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ Second.polygon (A n))
    (hr : Realized Q A D v ω) (b : Bool) (x : Pt) : U (axis b) ω x = select b x := by
  obtain ⟨l,q,hℓ,hq,_,_,_,hu,_⟩ := hr
  have h := (hu (axis b) {x} isCompact_singleton).tendsto_at (Set.mem_singleton x)
  apply tendsto_nhds_unique h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hℓ.eventually (bounded_windows hn hd hin ‖x‖),
    (hn.comp hℓ).eventually (eventually_ge_atTop 2)] with n he h₂
  have h₀ := he _ (hq n) 0 (by simp)
  rw [atOffset,smul_zero,add_zero] at h₀
  exact (coordinates_raw (hx _) (hs _) h₂ b h₀ (he _ (hq n) x le_rfl)).symm

lemma axis_grad (hc : OnCompacts ω φ G) (hu : ∀ b x, U (axis b) ω x = select b x)
    (b : Bool) : G (axis b) = if b then (0,1) else (1,0) := by
  have h (x : Pt) : evalGrad (G (axis b)) x = select b x := by
    apply tendsto_nhds_unique (hc.pointwise _ _)
    refine tendsto_const_nhds.congr' (.of_forall fun n => ?_)
    have hn := Nat.factorial_pos (φ n)
    change select b x = blow (axis b) ω (φ n).factorial x
    rw [blow,hu]
    cases b <;> simp [select] <;> field_simp
  have h₁ := h (1,0)
  have h₂ := h (0,1)
  cases b <;> simp [evalGrad_apply,select] at h₁ h₂ ⊢ <;> exact Prod.ext h₁ h₂

lemma gap_moment (ho : ∀ᵐ p ∂pairCount ν, orderedEnds p)
    (h : ∀ i j, bracket (pairCount ν) (test i) (test j) = det2 (G i) (G j))
    (hc : ∀ b, G (axis b) = if b then (0,1) else (1,0)) :
    (∫ p, p.2 - p.1 ∂pairCount ν) = 1 := by
  have he := h (axis false) (axis true)
  rw [hc,hc] at he
  simp only [ite_true,Bool.false_eq_true,ite_false,det2,mul_one,mul_zero,sub_zero] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [ho] with p hp
  obtain ⟨h₁,h₂,h₃⟩ := hp
  simp [axis,test,augment,coord,wedge,clip_eq (show p.1 ∈ Icc (0:ℝ) 1 from
    ⟨h₁.le,(h₂.trans h₃).le⟩),clip_eq (show p.2 ∈ Icc (0:ℝ) 1 from ⟨(h₁.trans h₂).le,h₃.le⟩)]

end
end BLBC.Sweep.Local

