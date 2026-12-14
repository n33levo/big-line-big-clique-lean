import BLBC.Section9.Changes

/-!
# The prefix vertex associated with a true affine cut
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

def indicatorAt (l i : Pt) := cutVector l.swap i
def foot (P : Finset Pt) (l : Pt) := point P (indicatorAt l)
def changes (P : Finset Pt) (a b : Pt) := P.filter fun k => indicatorAt a k ≠ indicatorAt b k

variable {P : Finset Pt} {a b i j x q : Pt} {L R : ℕ}

lemma indicator_def (l i : Pt) :
    indicatorAt l i = if i.2 < lineHeight l i.1 then 1 else 0 := by
  simp [indicatorAt,cutVector,line,lineHeight,add_comm]
  rfl

lemma join_def (i j : Pt) : indicatorAt (joinLine i j).swap = cutVector (joinLine i j) := rfl

lemma foot_repr (hx : InjOn Prod.fst (P : Set Pt)) (hn : 2 ≤ P.card) (l : Pt) :
    Second.represents P (foot P l) (indicatorAt l) := ⟨Second.cut_tile hx hn _,rfl⟩

lemma foot_join (hx : InjOn Prod.fst (P : Set Pt)) (i j : Pt) :
    foot P (joinLine i j).swap = origin P i j := (join_cut hx i j).symm

lemma foot_below (hx : InjOn Prod.fst (P : Set Pt)) (l : Pt) :
    foot P l = point P (fun k => if k ∈ belowCut P l then 1 else 0) := by
  apply point_eq
  intro k hk
  simp [indicator_def,belowCut,hk,X_true hx]

lemma foot_close (hx : InjOn Prod.fst (P : Set Pt)) (hn : 2 ≤ P.card)
    (hs : ∀ p ∈ P, p ∈ square) (hl : LineBound P L) (h : x ∈ polygon P) :
    dist x (foot P (carrier P x)) ≤ L / (P.card:ℝ) := by
  obtain ⟨a,b,hc,he⟩ := (carrier_exists P x).choose_spec.2 hx hn h
  rw [foot_below hx,carrier,he]
  exact cell_distance hs hl hc

lemma cut_bound (hx : InjOn Prod.fst (P : Set Pt)) (hn : 2 ≤ P.card)
    (hs : ∀ p ∈ P, p ∈ square) (hl : LineBound P L) {u : Pt}
    (h : back P.card R q u ∈ polygon P) :
    ‖zoom P.card (foot P (cut P q R u)) q‖ ≤ L + (R:ℝ)*‖u‖ := by
  have hn' : 0 < P.card := by omega
  have hc : 0 < (P.card:ℝ) := by positivity
  have he := (le_div_iff₀' hc).mp (foot_close hx hn hs hl h)
  rw [dist_comm] at he
  have ht := zoom_offset hn' q ((R:ℝ) • u)
  have he' := congrArg norm ht
  rw [zoom_norm,norm_smul,Real.norm_natCast] at he'
  rw [zoom_norm,cut]
  exact (mul_le_mul_of_nonneg_left (dist_triangle _ (back P.card R q u) _) hc.le).trans
    (by rw [mul_add]; exact add_le_add he he'.le)

end
end BLBC.Sweep.Layers

