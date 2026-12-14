import BLBC.Section6.OrderedCuts

/-!
# Evaluating the cuts at three actual abscissas
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset Set
noncomputable section

def column (A : Finset Pt) (x : ℝ) : Pt :=
  if h : 0 < A.card ∧ x ∈ Ico (0:ℝ) 1 then (exists_strip h.1 h.2).choose else 0

def abscissa (A : Finset Pt) (x : ℝ) := X A (column A x)

structure Stage where
  a : ℝ
  b : ℝ
  c : ℝ
  cuts : Param → Pt

def stage (A : Finset Pt) (l : Param → Pt) (x z y : ℝ) : Stage :=
  ⟨abscissa A x,abscissa A z,abscissa A y,l⟩

def Stage.spanD (s : Stage) := lineHeight (s.cuts 1) s.b - lineHeight (s.cuts 0) s.b
def Stage.Valid (s : Stage) : Prop := s.a < s.b ∧ s.b < s.c ∧ 0 < s.spanD

variable {A : ℕ → Finset Pt} {l : CutFamily} {P : Measure Pt} {x z y : ℝ}

lemma column_limit (hn : Tendsto (fun n => (A n).card) atTop atTop) (hx : x ∈ Ioo (0:ℝ) 1) :
    (∀ᶠ n in atTop, column (A n) x ∈ A n) ∧
      Tendsto (fun n => R (A n) (column (A n) x)) atTop (𝓝 x) := by
  have hev : ∀ᶠ n in atTop, column (A n) x ∈ A n ∧
      roundUp (A n).card x = R (A n) (column (A n) x) := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n h
    have h' : x ∈ Ico (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
    rw [column,dite_eq_left (And.intro h h')]
    exact ⟨(exists_strip h h').choose_spec.1,roundUp_strip h (exists_strip h h').choose_spec.2⟩
  exact ⟨hev.mono fun _ h => h.1, ((roundUp_limit hx.1.le).comp hn).congr'
    (hev.mono fun _ h => h.2)⟩

lemma abscissa_lt (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    ∀ᶠ n in atTop, abscissa (A n) x < abscissa (A n) y := by
  obtain ⟨hm,ht⟩ := column_limit hn ⟨hx,hxy.trans hy⟩
  obtain ⟨hm',ht'⟩ := column_limit hn ⟨hx.trans hxy,hy⟩
  filter_upwards [hm,hm',ht.eventually_lt ht' hxy] with n h h' he
  exact (R_strict_iff h h').mp he

lemma ColumnRanks.left (hc : ColumnRanks P x z y) {u v : Param} (h : u.1 < v.1) :
    dot (direction P x) (move P x z y u) < dot (direction P x) (move P x z y v) := by
  obtain ⟨_,_,_,_,h₁,_,h₂,_⟩ := hc
  rw [move,move,dot_left,dot_left]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast h) (div_pos h₁ h₂)

lemma ColumnRanks.right (hc : ColumnRanks P x z y) {u v : Param} (h : u.2 < v.2) :
    dot (direction P y) (move P x z y u) < dot (direction P y) (move P x z y v) := by
  obtain ⟨_,_,_,_,h₁,h₂,_,_⟩ := hc
  rw [move,move,dot_right,dot_right]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast h) (div_pos h₁ h₂)

lemma ColumnRanks.middle (hc : ColumnRanks P x z y) {u v : Param} (h : u.1+u.2 < v.1+v.2) :
    dot (direction P z) (move P x z y u) < dot (direction P z) (move P x z y v) := by
  obtain ⟨_,_,_,_,_,h₁,h₂,_⟩ := hc
  rw [move,move,dot_middle h₁ h₂,dot_middle h₁ h₂]
  exact_mod_cast h

def Compares (S : ℕ → Stage) (proj : Stage → ℝ) (f : Param → ℚ) : Prop :=
  ∀ u v, f u < f v → ∀ᶠ n in atTop,
    lineHeight ((S n).cuts u) (proj (S n)) < lineHeight ((S n).cuts v) (proj (S n))

theorem actual_columns (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hc : ColumnRanks P x z y) (hr : Respects A l P x z y) :
    let S := fun n => stage (A n) (l n) x z y
    (∀ᶠ n in atTop, (S n).Valid) ∧ Compares S Stage.a Prod.fst ∧
      Compares S Stage.b (fun k => k.1 + k.2) ∧ Compares S Stage.c Prod.snd := by
  obtain ⟨hx,hxz,hzy,hy⟩ := hc.1
  obtain ⟨h₁,t₁⟩ := column_limit hn ⟨hx,hxz.trans (hzy.trans hy)⟩
  obtain ⟨h₂,t₂⟩ := column_limit hn ⟨hx.trans hxz,hzy.trans hy⟩
  obtain ⟨h₃,t₃⟩ := column_limit hn ⟨(hx.trans hxz).trans hzy,hy⟩
  have hm : Compares (fun n => stage (A n) (l n) x z y) Stage.b (fun k => k.1+k.2) :=
    fun u v h => (hr z hc.2.2.1 u v (hc.middle h)).along h₂ t₂
  refine ⟨?_,fun u v h => (hr x hc.2.1 u v (hc.left h)).along h₁ t₁,hm,
    fun u v h => (hr y hc.2.2.2.1 u v (hc.right h)).along h₃ t₃⟩
  filter_upwards [abscissa_lt hn hx hxz (hzy.trans hy),abscissa_lt hn (hx.trans hxz) hzy hy,
    hm 0 1 (by norm_num)] with n hl hr' h
  exact ⟨hl,hr',sub_pos.mpr h⟩

end
end BLBC.Sweep
