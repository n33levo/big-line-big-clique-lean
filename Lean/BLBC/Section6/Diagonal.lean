import BLBC.Section6.Cuts

/-!
# One sequence of orders and displacements for all the cut tests
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset BoundedContinuousFunction
noncomputable section

variable {ι κ : Type} [Countable ι] [Countable κ]

theorem choose_stages (g : ℝ × ℕ → ι → ℝ) (a : ι → ℝ)
    (hg : ∀ i, Tendsto (fun p => g p i) stages (𝓝 (a i))) (N : ℕ → ℝ)
    (hn : Tendsto N atTop atTop) :
    ∃ (ε : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto ε atTop (𝓝[>] 0) ∧
      Tendsto (fun j => N (φ j) * ε j) atTop atTop ∧
      ∀ i, Tendsto (fun j => g (ε j,φ j) i) atTop (𝓝 (a i)) := by
  let G := fun p : ℝ × ℕ => (N p.2 * p.1,g p)
  let F : Filter (ℝ × (ι → ℝ)) := atTop ×ˢ 𝓝 a
  let H : Filter (ℝ × ℕ) := (𝓝[>] (0:ℝ)) ×ˢ atTop
  have h₁ : Tendsto (fun p : ℝ × ℕ => N p.2 * p.1) stages atTop := by
    apply Tendsto.curry (f := fun t n => N n * t)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hn.atTop_mul_const ht
  have hG : Tendsto G stages F := h₁.prodMk (tendsto_pi_nhds.mpr hg)
  have hne : NeBot (F ⊓ Filter.map G H) :=
    (stages_ne.map G).mono (le_inf hG (Filter.map_mono curry_le_prod))
  obtain ⟨θ,hθ,hlim⟩ := exists_seq_comp_tendsto hne
  obtain ⟨ψ,hψ,hinc⟩ := strictMono_subseq_of_tendsto_atTop hθ.snd
  have ht := hψ.tendsto_atTop
  exact ⟨fun j => (θ (ψ j)).1,fun j => (θ (ψ j)).2,hinc,hθ.fst.comp ht,hlim.fst.comp ht,
    fun i => (tendsto_pi_nhds.mp hlim.snd i).comp ht⟩

def changeCount (P : Finset Pt) (l l' : Pt) (f : ℝ → ℝ) (ε : ℝ) :=
  (cutSum P l' f - cutSum P l f) / (P.card * ε)

lemma gain_diff (A : ℕ → Finset Pt) (q v w : Pt) (f : ℝ → ℝ) (p : ℝ × ℕ) :
    cutGain A q w f p - cutGain A q v f p =
      changeCount (A p.2) (cutAt (A p.2) (q + p.1 • v))
        (cutAt (A p.2) (q + p.1 • w)) f p.1 := by
  unfold cutGain changeCount
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem witness_sequence {A : ℕ → Finset Pt} {L : ℕ} {q : Pt}
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hL : ∀ n, LineBound (A n) L)
    (hq : q ∈ Ω) (v : κ → Pt) (f : ι → ℝ →ᵇ ℝ) (F : ι → C(Pt,ℝ))
    (hl : ∀ i, ∀ S : Set Pt, IsCompact S → S ⊆ Ω →
      TendstoUniformlyOn (fun n => potential (A n) (f i)) (F i) atTop S)
    (hd : ∀ i, DifferentiableAt ℝ (F i) q) :
    ∃ (ε : ℕ → ℝ) (φ : ℕ → ℕ) (l : ℕ → κ → Pt),
      StrictMono φ ∧ Tendsto ε atTop (𝓝[>] 0) ∧
      Tendsto (fun j => (A (φ j)).card * ε j) atTop atTop ∧
      (∀ j k, avoids (A (φ j)) (l j k)) ∧
      ∀ i k k', Tendsto (fun j => changeCount (A (φ j)) (l j k) (l j k') (f i) (ε j))
        atTop (𝓝 (dot (partials (F i) q) (v k' - v k))) := by
  let g := fun p (i : ι × κ) => cutGain A q (v i.2) (f i.1) p
  let b := fun i : ι × κ => dot (partials (F i.1) q) (v i.2)
  obtain ⟨ε,φ,hφ,hε,hs,hg⟩ := choose_stages g b (fun i =>
    cutGain_limit hn hL hq (hl i.1) (hd i.1) (v i.2)) (fun n => ((A n).card:ℝ))
      (tendsto_natCast_atTop_atTop.comp hn)
  refine ⟨ε,φ,fun j k => cutAt (A (φ j)) (q + ε j • v k),hφ,hε,hs,
    fun j k => cutAt_avoids _ _,?_⟩
  intro i k k'
  have ht := (hg (i,k')).sub (hg (i,k))
  have he : b (i,k') - b (i,k) = dot (partials (F i) q) (v k' - v k) := by
    simp only [b,dot,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [he] at ht
  exact ht.congr' (Eventually.of_forall fun j => gain_diff A q (v k) (v k') (f i) (ε j,φ j))

end
end BLBC.Sweep
