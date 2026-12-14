import BLBC.Section8.Pointed
import BLBC.Section8.Counts

/-!
# A compact encoding for the local process

Use one list of marked pairs per half-open unit square of the
integer grid. An occupied entry retains both endpoint velocities,
the location relative to the square, the hidden flag, the chosen
blocker's abscissa and the deletion flag. Padding entries have a
false occupancy flag. No ordering is imposed on equal locations.
-/
namespace BLBC.Sweep.Local
open MeasureTheory Filter Topology Set Metric BoundedContinuousFunction
open scoped NNReal
noncomputable section

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

abbrev Grid := ℤ × ℤ
abbrev UnitCoord := ↥(Icc (0:ℝ) 1)
abbrev CompactMark := UnitCoord × EReal × EReal
abbrev Payload := (UnitCoord × UnitCoord) × CompactMark × CompactMark × Bool × UnitCoord × Bool
abbrev Slot := Bool × Payload
abbrev Records := Grid → ℕ → Slot

def unitCoord (x : ℝ) : UnitCoord := ⟨clip x,clip_mem x⟩
def pack (p v : Pt) : CompactMark := (unitCoord p.1,v.1,v.2)
def unpack (b : CompactMark) : Second.EndMark := (b.1,b.2.1.toReal,b.2.2.toReal)
def offset (r : Slot) : Pt := (r.2.1.1,r.2.1.2)
def first (r : Slot) := r.2.2.1
def last (r : Slot) := r.2.2.2.1
def blocked (r : Slot) := r.2.2.2.2.1
def blockerX (r : Slot) : ℝ := r.2.2.2.2.2.1
def deleted (r : Slot) := r.2.2.2.2.2.2
def padding : Slot :=
  (false,(unitCoord 0,unitCoord 0),pack 0 0,pack 0 0,false,unitCoord 0,false)

lemma unpack_pack {p : Pt} (hp : p ∈ square) (v : Pt) : unpack (pack p v) = (p.1,v) := by
  simp [unpack,pack,unitCoord,clip_eq hp.1]

lemma unitCoord_cont : Continuous unitCoord := clip.continuous.subtype_mk _
lemma offset_cont : Continuous offset := by unfold offset; fun_prop
lemma first_cont : Continuous first := by unfold first; fun_prop
lemma last_cont : Continuous last := by unfold last; fun_prop
lemma blocked_cont : Continuous blocked := by unfold blocked; fun_prop
lemma blockerX_cont : Continuous blockerX := by unfold blockerX; fun_prop
lemma deleted_cont : Continuous deleted := by unfold deleted; fun_prop

abbrev Test := Augment Probe
def test (i : Test) := augment probe i
def lip (i : Test) := augmentK probeK i
/-- The Euclidean projection is nonexpansive. The compact space of signals
uses the product distance, so we allow the fixed comparison factor 2. -/
def bound (i : Test) := 2 * (‖test i‖₊ + 2 * lip i)

lemma test_lip (i : Test) : LipschitzOnWith (lip i) (test i) (Icc 0 1) :=
  augment_lip (fun j => (probe_lip j).lipschitzOnWith) i

abbrev Signal (i : Test) := ↥(anchored (bound i))
abbrev Signals := (i : Test) → Signal i

instance (i : Test) : CompactSpace (Signal i) :=
  isCompact_iff_compactSpace.mp (anchored_compact _)

instance (i : Test) : SecondCountableTopology (Signal i) := by
  let _ := TopologicalSpace.metrizableSpaceMetric (Signal i)
  infer_instance

instance (i : Test) : MeasurableSpace (Signal i) := borel _
instance (i : Test) : BorelSpace (Signal i) := ⟨rfl⟩

abbrev Process := Pt × Records × Signals

lemma records_compact : CompactSpace Records := by infer_instance
lemma signals_compact : CompactSpace Signals := by infer_instance
lemma process_metrizable : TopologicalSpace.MetrizableSpace Process := by infer_instance
lemma process_second_countable : SecondCountableTopology Process := by infer_instance
lemma process_borel : BorelSpace Process := by infer_instance

def allowed (Q : Set Pt) : Set Process := Q ×ˢ univ

lemma allowed_compact {Q : Set Pt} (hc : IsCompact Q) : IsCompact (allowed Q) :=
  hc.prod isCompact_univ

end
end BLBC.Sweep.Local
