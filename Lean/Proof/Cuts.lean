import BLBC.Section8.FixedColumns
import Paper.Display.Estimates

/-! Page 24. Use the difference of actual counts from (11.5) in the comparisons. -/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


namespace AsWritten
variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {ω : Process} {Q : Set Pt} {δ : ℝ} {G : Test → Pt}
  {φ : ℕ → ℕ} {q : ℕ → Pt} {L : ℕ} {P : Measure Pt} {x z y : ℝ}

lemma make_comparison [IsFiniteMeasure P]
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt)) (R : ℕ → ℕ) (hR : ∀ n, 0 < R n)
    (l : CutFamily)
    (ht : ∀ (i : Probe) (k : Param),
      Tendsto (fun n => centered (A n) (q n) (.inl i) (R n) (l n k) -
        centered (A n) (q n) (.inl i) (R n) (l n 0)) atTop
        (𝓝 (dot (vectorIntegral (derivative P) (probe i)) (Sweep.move P x z y k)))) :
    comparesAt l P x z y := by
  intro r hr a b h
  have hv : 0 < dot (direction P r) (Sweep.move P x z y b - Sweep.move P x z y a) := by
    simp only [dot,Prod.fst_sub,Prod.snd_sub] at h ⊢
    linarith only [h]
  obtain ⟨⟨i,hi,hi'⟩,⟨j,hj,hj'⟩⟩ := hr.witness hv
  have inc (k : Probe) (hk : 0 < dot (vectorIntegral (derivative P) (probe k))
      (Sweep.move P x z y b - Sweep.move P x z y a)) :
      ∀ᶠ n in atTop, centered (A n) (q n) (.inl k) (R n) (l n a) <
        centered (A n) (q n) (.inl k) (R n) (l n b) := by
    refine ((ht k a).eventually_lt (ht k b) ?_).mono fun n he => (sub_lt_sub_iff_right _).mp he
    simp only [dot,Prod.fst_sub,Prod.snd_sub] at hk ⊢
    linarith only [hk]
  filter_upwards [inc i hi',inc j hj'] with n h₁ h₂
  obtain ⟨a,_,ha,ha'⟩ := strict_gain (hx n) (hR n) h₁
  obtain ⟨b,_,hb,hb'⟩ := strict_gain (hx n) (hR n) h₂
  exact between_heights (hi ha) (hj hb) ha' hb'

theorem comparable_lines [IsFiniteMeasure P]
    (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hl : ∀ n, LineBound (A n) L)
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hd : 0 < δ)
    (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ Second.polygon (A n))
    (hr : Realized Q A D v ω) (hφ : StrictMono φ) (hc : OnCompacts ω φ G)
    (hg : ∀ i, G i = vectorIntegral (derivative P) (test i)) (x z y : ℝ) :
    ∃ l : CutFamily, comparesAt l P x z y := by
  obtain ⟨s,q,hs',hq,ht,_⟩ := hr
  let u := Sweep.move P x z y
  let f := fun p (i : Probe × Param) => positions (A ∘ s) q φ (.inl i.1) p (u i.2) -
      positions (A ∘ s) q φ (.inl i.1) p (u 0)
  let g := fun i : Probe × Param => dot (vectorIntegral (derivative P) (probe i.1)) (u i.2)
  have ht' (i : Probe × Param) : Tendsto (fun p => f p i) iter (𝓝 (g i)) := by
    have h := equation_11_5 (A := A ∘ s) (D := D ∘ s) (v := v ∘ s)
      (fun _ => hx _) (fun _ => hs _) (fun _ => hl _) (hn.comp hs') hd (hs'.eventually hin) hq ht
      hφ hc (.inl i.1) (isCompact_singleton (x := u i.2))
    have hu : u 0 = 0 := by
      simp [u,Sweep.move,cutDirection,Prod.ext_iff]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h ε hε] with p hp
    have e := hp (u i.2) (Set.mem_singleton _)
    rw [hg,evalGrad_apply] at e
    dsimp only [f,g]
    rw [hu,Real.dist_eq,positions,positions,gainAt,gainAt,centered,centered,← sub_div,
      sub_sub_sub_cancel_right]
    exact e
  obtain ⟨θ,_,hθ⟩ := iter_diag f g ht'
  let n := fun j => s (θ j).2
  let R := fun j => (φ (θ j).1).factorial
  let l : CutFamily := fun j k => cut (A (n j)) (q (θ j).2) (R j) (u k)
  exact ⟨l,make_comparison (A := A ∘ n) (q := fun j => q (θ j).2)
    (fun _ => hx _) R (fun _ => Nat.factorial_pos _) l (fun i k => hθ (i,k))⟩


end AsWritten
end
end BLBC.Sweep.Local
