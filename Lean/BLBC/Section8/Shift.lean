import BLBC.Section8.Grid
import BLBC.Section8.Translation

/-!
# The integer translations of the local configuration
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

def shiftSignals (g : Grid) (u : Signals) : Signals := fun i =>
  ⟨recenter (vector g) (u i).val,recenter_mem _ (u i).property⟩

def shiftRecords (g : Grid) (r : Records) : Records := fun h => r (h+g)
def shift (g : Grid) (ω : Process) : Process :=
  (ω.1,shiftRecords g ω.2.1,shiftSignals g ω.2.2)
def move (n : ℕ) (g : Grid) (ω : Process) : Process :=
  (atOffset n ω.1 (vector g),(shift g ω).2)

lemma vector_add (g h : Grid) : vector (g+h) = vector g + vector h := by
  ext <;> simp [vector]

lemma vector_zero : vector 0 = 0 := by ext <;> simp [vector]

lemma shift_cont (g : Grid) : Continuous (shift g) := by
  have hr : Continuous (shiftRecords g) := continuous_pi fun _ => continuous_apply _
  have hs : Continuous (shiftSignals g) := continuous_pi fun i =>
    ((recenter_cont _).comp (continuous_subtype_val.comp (continuous_apply i))).subtype_mk _
  exact continuous_fst.prodMk ((hr.comp continuous_snd.fst).prodMk (hs.comp continuous_snd.snd))

lemma move_cont (n : ℕ) (g : Grid) : Continuous (move n g) :=
  (continuous_fst.add continuous_const).prodMk (shift_cont g).snd

lemma shift_zero (ω : Process) : shift 0 ω = ω := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext h
    simp [shift,shiftRecords]
  · funext i
    apply Subtype.ext
    ext z
    have h : (ω.2.2 i).val 0 = 0 := (ω.2.2 i).property.2
    simp [shift,shiftSignals,recenter,vector_zero,h]

lemma shift_add (g h : Grid) (ω : Process) : shift g (shift h ω) = shift (g+h) ω := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    simp [shift,shiftRecords,add_assoc]
  · funext i
    apply Subtype.ext
    ext z
    simp [shift,shiftSignals,recenter,vector_add,add_assoc]

variable {P : Finset Pt} {D : SimpleGraph Pt} {w : Pt → Pt} {q : Pt}

lemma site_translate (hn : 0 < P.card) (q : Pt) (g : Grid) (i : Index) :
    site P (atOffset P.card q (vector g)) i = site P q i - vector g := by
  unfold site zoom atOffset
  rw [← sub_sub,smul_sub,smul_inv_smul₀ (by positivity : (P.card:ℝ) ≠ 0)]

lemma cluster_translate (hn : 0 < P.card) (q : Pt) (g h : Grid) :
    cluster P h (atOffset P.card q (vector g)) = cluster P (h+g) q := by
  ext i
  rw [cluster_mem,cluster_mem,site_translate hn,sub_sub,vector_add,add_comm (vector h)]

lemma records_translate (hn : 0 < P.card) (q : Pt) (g : Grid) :
    records P D w (atOffset P.card q (vector g)) = shiftRecords g (records P D w q) := by
  funext h k
  simp only [records,shiftRecords,cluster_translate hn]
  unfold readSlot
  cases (cluster P (h+g) q).toList[k]? with
  | none => rfl
  | some i =>
    simp only [entry,site_translate hn,sub_sub,vector_add,add_comm (vector h)]

lemma signals_translate (P : Finset Pt) (q : Pt) (g : Grid) :
    signals P (atOffset P.card q (vector g)) = shiftSignals g (signals P q) := by
  funext i
  exact Subtype.ext (translate_pointed _ _ _ _).symm

lemma raw_translate (hn : 0 < P.card) (D : SimpleGraph Pt) (w : Pt → Pt) (g : Grid) :
    raw P D w ∘ translated ((P.card:ℝ)⁻¹ • vector g) = move P.card g ∘ raw P D w := by
  funext q
  exact Prod.ext rfl (Prod.ext (records_translate hn q g) (signals_translate P q g))

end
end BLBC.Sweep.Local
