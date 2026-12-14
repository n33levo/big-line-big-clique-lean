import BLBC.Section9.SlotLimits

/-!
# Fixing one realization from Lemma 8.3
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

structure Scene (ξ : Measure ℝ) (ω : Process) (φ : ℕ → ℕ) where
  L : ℕ
  t : ℕ
  Δ : ℕ
  B : ℕ
  P : ℕ → Finset Pt
  D : ℕ → SimpleGraph Pt
  v : ℕ → Pt → Pt
  q : ℕ → Pt
  Q : Set Pt
  δ : ℝ
  ν : ProbabilityMeasure Pt
  pred : Pred t
  thm : ThmBound L t Δ B
  adm : ∀ n, Admissible L t Δ (P n) (D n)
  motion : ∀ n, IsMotion (P n) (v n)
  inj : ∀ n, InjOn Prod.fst (P n : Set Pt)
  unit : ∀ n, ∀ x ∈ P n, x ∈ square
  grow : Tendsto (fun n => (P n).card) atTop atTop
  unit_ae : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1
  prod : (ν : Measure Pt) = ξ.prod unitVolume
  spatial : Tendsto (fun n => empirical (P n) id) atTop (𝓝 ν)
  pos : 0 < δ
  interior : ∀ᶠ n in atTop, cthickening δ Q ⊆ polygon (P n)
  center : ∀ n, q n ∈ Q
  center_lim : Tendsto q atTop (𝓝 ω.1)
  inside : ω.1 ∈ linear ξ '' domain
  conv : Tendsto (fun n => raw (P n) (D n) (v n) (q n)) atTop (𝓝 ω)
  valid : validLists ω
  proper : properMarks ξ ω
  regularity : ∀ R : ℝ, ∀ᶠ n in atTop,
    (hits (P n) (pairs (P n)) (closedBall 0 R) (q n)).card ≤ ∑ h ∈ box R, size ω h ∧
    ∀ i ∈ pairs (P n), ‖site (P n) (q n) i‖ ≤ R → ¬ (D n).Adj i.1 i.2
  mono : StrictMono φ
  gradients_lim : OnCompacts ω φ (gradients ξ)

variable {ξ : Measure ℝ} {ω : Process} {φ : ℕ → ℕ}

theorem scene_exists {L t Δ B : ℕ} {P : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt}
    {v : ℕ → Pt → Pt} {Q : Set Pt} {δ : ℝ} {ν : ProbabilityMeasure Pt}
    (hpred : Pred t) (hB : ThmBound L t Δ B) (ha : ∀ n, Admissible L t Δ (P n) (D n))
    (hw : ∀ n, IsMotion (P n) (v n)) (hx : ∀ n, InjOn Prod.fst (P n : Set Pt))
    (hs : ∀ n, ∀ x ∈ P n, x ∈ square) (hn : Tendsto (fun n => (P n).card) atTop atTop)
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (he : (ν : Measure Pt) = ξ.prod unitVolume)
    (hp : Tendsto (fun n => empirical (P n) id) atTop (𝓝 ν))
    (hd : 0 < δ) (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ polygon (P n))
    (hsub : Q ⊆ linear ξ '' domain) (hq : ω.1 ∈ Q)
    (hr : Realized Q P D v ω) (hval : validLists ω) (hproper : properMarks ξ ω)
    (hφ : StrictMono φ) (hg : OnCompacts ω φ (gradients ξ)) :
    Nonempty (Scene ξ ω φ) := by
  obtain ⟨j,q,hj,hc,ht,hlim,_,_,hreg⟩ := hr
  exact ⟨⟨L,t,Δ,B,P ∘ j,D ∘ j,v ∘ j,q,Q,δ,ν,hpred,hB,fun n => ha (j n),fun n => hw (j n),
    fun n => hx (j n),fun n => hs (j n),hn.comp hj,hξ,he,hp.comp hj,hd,hj.eventually hin,
    hc,hlim,hsub hq,ht,hval,hproper,hreg,hφ,hg⟩⟩

namespace Scene
variable (s : Scene ξ ω φ)

lemma lines (n : ℕ) : LineBound (s.P n) s.L := (s.adm n).1

lemma large : ∀ᶠ n in along, 2 ≤ (s.P n).card :=
  (s.grow.eventually (eventually_ge_atTop 2)).filter_mono along_le

def mark (s : Scene ξ ω φ) (n : ℕ) := physical (s.P n) (s.D n) (s.v n) (s.q n)
def endpoint (s : Scene ξ ω φ) (n : ℕ) (i : Pt) : EndMark := (i.1,s.v n i)
def loc (s : Scene ξ ω φ) (n : ℕ) := site (s.P n) (s.q n)
def prefixAt (s : Scene ξ ω φ) (n : ℕ) (a : Pt) :=
  zoom (s.P n).card (foot (s.P n) a) (s.q n)

lemma counts (i : Test) {K : Set Pt} (hK : IsCompact K) :
    TendstoUniformlyOn (Local.positions s.P s.q φ i) (evalGrad (gradients ξ i)) iter K :=
  carrier_limit s.inj s.unit s.lines s.grow s.pos s.interior s.center s.conv s.mono s.gradients_lim i hK

end Scene

end
end BLBC.Sweep.Layers

