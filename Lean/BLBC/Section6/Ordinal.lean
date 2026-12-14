import BLBC.Section6.ActualColumns
import BLBC.Section6.ThreeCol

/-!
# The ordinal comparison for the true affine cuts
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset
noncomputable section

def Stage.γ (s : Stage) := (s.b - s.a) / (s.c - s.a)
def Stage.delta (s : Stage) (k : Param) (u : ℝ) :=
  lineHeight (s.cuts k) u - lineHeight (s.cuts 0) u
def Stage.leftVal (s : Stage) (k : Param) := (1 - s.γ) * s.delta k s.a / s.spanD
def Stage.rightVal (s : Stage) (k : Param) := s.γ * s.delta k s.c / s.spanD

lemma Stage.Valid.gamma {s : Stage} (h : s.Valid) : 0 < s.γ ∧ s.γ < 1 := by
  have hp := sub_pos.mpr (h.1.trans h.2.1)
  exact ⟨div_pos (sub_pos.mpr h.1) hp,(div_lt_one hp).mpr (sub_lt_sub_right h.2.1 _)⟩

lemma Stage.Valid.affine {s : Stage} (h : s.Valid) (l : Pt) :
    lineHeight l s.b = (1-s.γ) * lineHeight l s.a + s.γ * lineHeight l s.c := by
  have hp := sub_pos.mpr (h.1.trans h.2.1)
  unfold lineHeight Stage.γ
  field_simp
  ring

def Stage.values (s : Stage) (u v : ℚ) : Fin 3 → ℝ :=
  ![lineHeight (s.cuts (u,v)) s.a, lineHeight (s.cuts (u,v)) s.b, lineHeight (s.cuts (u,v)) s.c]

def OrdinalLimits (S : ℕ → Stage) : Prop :=
  ∀ k : Param, Tendsto (fun j => (S j).leftVal k) atTop (𝓝 ((k.1:ℝ)/2)) ∧
    Tendsto (fun j => (S j).rightVal k) atTop (𝓝 ((k.2:ℝ)/2))

theorem apply_ordinal {S : ℕ → Stage} (hv : ∀ᶠ n in atTop, (S n).Valid)
    (hl : Compares S Stage.a Prod.fst) (hm : Compares S Stage.b (fun k => k.1 + k.2))
    (hr : Compares S Stage.c Prod.snd) : OrdinalLimits S := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hv
  have hs : ∀ j, (S (j+N)).Valid := fun j => hN _ (Nat.le_add_left N j)
  have ht := tendsto_add_atTop_nat N
  intro k
  have hh := ThreeCol.ordinal_heights (fun j => (S (j+N)).values) (fun j => (S (j+N)).γ)
    (fun j => (hs j).gamma) (fun j u v => (hs j).affine ((S (j+N)).cuts (u,v)))
    (fun u v u' v' h => ht.eventually (hl (u,v) (u',v') h))
    (fun u v u' v' h => ht.eventually (hm (u,v) (u',v') h))
    (fun u v u' v' h => ht.eventually (hr (u,v) (u',v') h)) k.1 k.2
  rw [← tendsto_add_atTop_iff_nat N,← tendsto_add_atTop_iff_nat (f := fun j => (S j).rightVal k) N]
  exact hh

theorem actual_ordinal {A : ℕ → Finset Pt} {l : CutFamily} {P : Measure Pt} {x z y : ℝ}
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hc : ColumnRanks P x z y) (hr : Respects A l P x z y) :
    let S := fun n => stage (A n) (l n) x z y
    (∀ᶠ n in atTop, (S n).Valid) ∧ OrdinalLimits S := by
  obtain ⟨hv,hl,hm,hr'⟩ := actual_columns hn hc hr
  exact ⟨hv,apply_ordinal hv hl hm hr'⟩

end
end BLBC.Sweep
