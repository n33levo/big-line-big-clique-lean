import BLBC.Section6.ThreeCol
import Mathlib.Algebra.Module.Rat
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Rat

/-! Page 14. Left limits on rational pairs and the additive equation. -/
namespace BLBC.Manuscript.Columns
open Filter Topology Set
noncomputable section
abbrev Q := ℚ × ℚ
def first (p : Q) : ℝ := p.1
def second (p : Q) : ℝ := p.2
def total (p : Q) : ℝ := first p + second p
def cut (f a : Q → ℝ) (s : ℝ) := {z | ∃ p, a p < s ∧ z = f p}
def left (f a : Q → ℝ) (s : ℝ) := sSup (cut f a s)

structure Ordered (f a : Q → ℝ) : Prop where
  compare : ∀ p q, a p < a q → f p ≤ f q
  dense : ∀ x y : ℝ, x < y → ∃ p, x < a p ∧ a p < y

variable {f a : Q → ℝ}

lemma Ordered.bdd (h : Ordered f a) (s : ℝ) : BddAbove (cut f a s) := by
  obtain ⟨p,hp,-⟩ := h.dense s (s+1) (by linarith)
  refine ⟨f p,?_⟩
  rintro z ⟨q,hq,rfl⟩
  exact h.compare q p (hq.trans hp)

lemma Ordered.ne (h : Ordered f a) (s : ℝ) : (cut f a s).Nonempty := by
  obtain ⟨p,-,hp⟩ := h.dense (s-1) s (by linarith)
  exact ⟨_,p,hp,rfl⟩

lemma Ordered.mono (h : Ordered f a) : Monotone (left f a) := by
  intro s t hst
  apply csSup_le (h.ne s)
  rintro z ⟨p,hp,rfl⟩
  exact le_csSup (h.bdd t) ⟨p,hp.trans_le hst,rfl⟩

lemma Ordered.limit (h : Ordered f a) (p : ℕ → Q) (s : ℝ)
    (hp : ∀ n, a (p n) < s) (ht : Tendsto (fun n => a (p n)) atTop (𝓝 s)) :
    Tendsto (fun n => f (p n)) atTop (𝓝 (left f a s)) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨_,⟨q,hq,rfl⟩,h'⟩ := exists_lt_of_lt_csSup (h.ne s) hz
    filter_upwards [ht.eventually (lt_mem_nhds hq)] with n hn
    exact h'.trans_le (h.compare q _ hn)
  · intro z hz
    exact Eventually.of_forall fun n => lt_of_le_of_lt
      (le_csSup (h.bdd s) ⟨p n,hp n,rfl⟩) hz

lemma approximate (s : ℝ) :
    ∃ p : ℕ → ℚ, (∀ n, (p n : ℝ) < s) ∧ Tendsto (fun n => (p n : ℝ)) atTop (𝓝 s) := by
  choose p hp using fun n : ℕ =>
    exists_rat_btwn (show s - 1/((n:ℝ)+1) < s by exact sub_lt_self _ (by positivity))
  refine ⟨p,fun n => (hp n).2,?_⟩
  have h := tendsto_const_nhds (x := s) |>.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => (hp n).1.le) (fun n => (hp n).2.le)

lemma below (g : ℝ → ℝ) (h : Continuous g) (s b : ℝ) (hb : ∀ q : ℚ, q < s → g q ≤ b) :
    g s ≤ b := by
  obtain ⟨p,hp,ht⟩ := approximate s
  exact le_of_tendsto (h.continuousAt.tendsto.comp ht) (Eventually.of_forall fun n => hb _ (hp n))

lemma identify (h : Ordered f a) (hc : Continuous (left f a)) (p : Q) : f p = left f a (a p) := by
  apply le_antisymm
  · have hx := below (fun t => -left f a (-t)) (by fun_prop) (-(a p)) (-(f p)) (by
      intro q hq
      exact neg_le_neg (le_csSup (h.bdd _) ⟨p,by linarith,rfl⟩))
    simpa using hx
  · apply csSup_le (h.ne _)
    rintro z ⟨q,hq,rfl⟩
    exact h.compare _ _ hq

theorem cauchy (H : ℝ → ℝ) (hm : Monotone H)
    (he : ∀ s t, H (s+t) = H s + H t - H 0) :
    ∀ s, H s = (H 1 - H 0) * s + H 0 := by
  let A : ℝ →+ ℝ := { toFun := fun s => H s - H 0
                      map_zero' := sub_self _
                      map_add' := fun s t => by linarith [he s t] }
  have hq (q : ℚ) : H q = (H 1 - H 0) * q + H 0 := by
    have h := map_rat_smul A q (1:ℝ)
    simp only [Rat.smul_def, mul_one] at h
    change H q - H 0 = (q : ℝ) * (H 1 - H 0) at h
    linarith
  intro s
  have h₁ := below (fun x => (H 1 - H 0) * x + H 0) (by fun_prop) s (H s)
    (fun q h => by rw [← hq]; exact hm h.le)
  have h₂ := below (fun x => -((H 1 - H 0) * (-x) + H 0)) (by fun_prop) (-s) (-H s)
    (fun q h => by rw [← Rat.cast_neg, ← hq]; apply neg_le_neg; apply hm; push_cast; linarith)
  linarith

theorem uniqueness (f g : Q → ℝ) (hf : Ordered f first) (hg : Ordered g second)
    (hs : Ordered (f+g) total) (h₀ : f (0,0) = 0 ∧ g (0,0) = 0)
    (h₁ : f (1,1) + g (1,1) = 1) (p : Q) :
    f p = first p / 2 ∧ g p = second p / 2 := by
  let U := left f first
  let V := left g second
  let H := left (f+g) total
  have e (s t : ℝ) : U s + V t = H (s+t) := by
    obtain ⟨u,hu,htu⟩ := approximate s
    obtain ⟨v,hv,htv⟩ := approximate t
    let a : ℕ → Q := fun n => (u n,v n)
    exact tendsto_nhds_unique ((hf.limit a s hu htu).add (hg.limit a t hv htv))
      (hs.limit a (s+t) (fun n => add_lt_add (hu n) (hv n)) (htu.add htv))
  have he0 : U 0 + V 0 = H 0 := by simpa using e 0 0
  have h (s t) : H (s+t) = H s + H t - H 0 := by
    have h' := e s 0
    have h'' := e 0 t
    simp only [add_zero,zero_add] at h' h''
    linarith [e s t]
  let c := H 1 - H 0
  have hu (s) : U s = c*s + U 0 := by
    have h' := e s 0
    rw [add_zero] at h'
    unfold c
    linarith [cauchy H hs.mono h s]
  have hv (t) : V t = c*t + V 0 := by
    have h' := e 0 t
    rw [zero_add] at h'
    unfold c
    linarith [cauchy H hs.mono h t]
  have hfu (q) : f q = c * first q + U 0 := (identify hf
    (show Continuous U by rw [show U = _ from funext hu]; fun_prop) q).trans (hu _)
  have hgv (q) : g q = c * second q + V 0 := (identify hg
    (show Continuous V by rw [show V = _ from funext hv]; fun_prop) q).trans (hv _)
  rw [hfu,hgv] at h₀ h₁
  simp only [first,second,Rat.cast_zero,Rat.cast_one, mul_zero,mul_one,zero_add] at h₀ h₁
  have hc : c = 1/2 := by linarith [h₀.1,h₀.2]
  rw [hfu,hgv,hc,h₀.1,h₀.2]
  constructor <;> ring

end
end BLBC.Manuscript.Columns
