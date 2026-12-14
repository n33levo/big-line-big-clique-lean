import Manuscript.RankTests
import BLBC.Section4.Triangle
import BLBC.Section7.Restriction
import BLBC.Section8.MeanProduct

/-! The same rational rectangle grids serve in Lemmas 5.2 and 11.2.
Each nonempty cell in the unit square is a product of intervals.
We include the degenerate cells at 1. -/
namespace BLBC.Sweep.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 3000
variable {p : ℕ} {r : ℕ × ℕ}


def label (p : ℕ) (z : Pt) := (bin p z.1,bin p z.2)
def cells (p : ℕ) := Finset.range (p+1) ×ˢ Finset.range (p+1)
def rect (p : ℕ) (r : ℕ × ℕ) := {z | label p z = r}

lemma rect_meas (p r) : MeasurableSet (rect p r) := by
  have hl : Measurable (label p) :=
    ((bin_mono p).measurable.comp measurable_fst).prodMk
      ((bin_mono p).measurable.comp measurable_snd)
  exact hl (measurableSet_singleton _)

lemma away {μ : Measure ℝ} [NullSingletonClass μ] (hp : 0 < p) :
    ∀ᵐ x ∂μ, ∀ᶠ y in 𝓝 x, bin p y = bin p x := by
  filter_upwards [(Set.countable_range (fun k : ℕ => (k:ℝ)/p)).ae_notMem μ] with x hx
  have ne (k : ℕ) : (p:ℝ)*x ≠ k := fun e => hx ⟨k,by
    rw [div_eq_iff (by positivity : (p:ℝ) ≠ 0),← e,mul_comm]⟩
  have hc := (continuous_const.mul continuous_id : Continuous (fun t : ℝ => (p:ℝ)*t)).tendsto x
  rcases lt_or_ge ((p:ℝ)*x) 0 with h|h
  · filter_upwards [hc.eventually_lt_const (show (p:ℝ)*x < 1 by linarith)] with y hy
    exact (Nat.floor_eq_zero.mpr hy).trans (Nat.floor_eq_zero.mpr (by linarith : (p:ℝ)*x < 1)).symm
  have h₁ : (bin p x:ℝ) < p * x := (Nat.floor_le h).lt_of_ne (ne _).symm
  have h₂ : (p:ℝ) * x < bin p x + 1 := Nat.lt_floor_add_one _
  filter_upwards [hc.eventually_const_lt h₁,hc.eventually_lt_const h₂] with y ha hb
  exact (Nat.floor_eq_iff (by exact le_trans (Nat.cast_nonneg _) ha.le)).mpr ⟨ha.le,hb⟩

lemma avoids {μ : Measure ℝ} [SFinite μ] [NullSingletonClass μ] (hp : 0 < p) (r) :
    ∀ᵐ z ∂μ.prod μ, z ∉ frontier (rect p r) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (away hp),
    Measure.quasiMeasurePreserving_snd.ae (away hp)] with z h₁ h₂
  have h : ∀ᶠ y in 𝓝 z, label p y = label p z := by
    filter_upwards [(continuous_fst.tendsto z).eventually h₁,(continuous_snd.tendsto z).eventually h₂]
      with y hx hy using Prod.ext hx hy
  intro he
  rcases (mem_closure_iff_frequently.mp he.1).and_eventually h |>.exists with ⟨x,hx,he'⟩
  exact he.2 (mem_interior_iff_mem_nhds.mpr (h.mono fun _ hy => hy.trans (he'.symm.trans hx)))

def corner (p : ℕ) (r : ℕ × ℕ) : Pt := ((r.1:ℝ)/p,(r.2:ℝ)/p)

lemma label_mem {z : Pt} (hz : z ∈ square) (p : ℕ) : label p z ∈ cells p :=
  mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bin_le p hz.1.2)),
    mem_range.mpr (Nat.lt_succ_of_le (bin_le p hz.2.2))⟩

lemma corner_tendsto {z : Pt} (hz : z ∈ square) :
    Tendsto (fun p => corner p (label p z)) atTop (𝓝 z) := by
  have h (x : ℝ) (hx : 0 ≤ x) : Tendsto (fun p => (bin p x:ℝ)/p) atTop (𝓝 x) := by
    have h' : Tendsto (fun p : ℕ => x - 1/(p:ℝ)) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub
        ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with p hp
      rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity : 0 < (p:ℝ)),mul_comm]
      exact (Nat.lt_floor_add_one _).le
    · filter_upwards [eventually_gt_atTop 0] with p hp
      rw [div_le_iff₀ (by positivity : 0 < (p:ℝ)),mul_comm]
      exact Nat.floor_le (by positivity)
  exact (h _ hz.1.1).prodMk_nhds (h _ hz.2.1)

end
end BLBC.Sweep.Paper
