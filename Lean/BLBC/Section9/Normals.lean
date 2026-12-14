import BLBC.Section9.Plane

/-!
# Unit affine functionals and the transformed middle cut
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

def normals := {z : Pt3 | z.1^2 + z.2.1^2 + z.2.2^2 = 1}

def valueAt (z : Pt3) (x y : ℝ) := z.1 + z.2.1*x + z.2.2*y

lemma normals_compact : IsCompact normals := by
  have hc : IsClosed normals := isClosed_eq (by fun_prop) continuous_const
  apply (isCompact_Icc (a := ((-1,-1,-1) : Pt3)) (b := ((1,1,1) : Pt3))).of_isClosed_subset hc
  rintro ⟨x,y,z⟩ h
  change x^2+y^2+z^2=1 at h
  have h₁ : x^2 ≤ 1 := by nlinarith [sq_nonneg y,sq_nonneg z]
  have h₂ : y^2 ≤ 1 := by nlinarith [sq_nonneg x,sq_nonneg z]
  have h₃ : z^2 ≤ 1 := by nlinarith [sq_nonneg x,sq_nonneg y]
  have hb {a : ℝ} (ha : a^2 ≤ 1) : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith
  exact ⟨⟨(hb h₁).1,(hb h₂).1,(hb h₃).1⟩,(hb h₁).2,(hb h₂).2,(hb h₃).2⟩

lemma normal_ne {z : Pt3} (hz : z ∈ normals) : z.1 ≠ 0 ∨ z.2.1 ≠ 0 ∨ z.2.2 ≠ 0 := by
  by_contra! h
  simp [normals,h] at hz

lemma value_limit {z : ℕ → Pt3} {x y : ℕ → ℝ} {a : Pt3} {b c : ℝ}
    (hz : Tendsto z along (𝓝 a)) (hx : Tendsto x along (𝓝 b)) (hy : Tendsto y along (𝓝 c)) :
    Tendsto (fun n => valueAt (z n) (x n) (y n)) along (𝓝 (valueAt a b c)) :=
  (hz.fst_nhds.add (hz.snd_nhds.fst_nhds.mul hx)).add (hz.snd_nhds.snd_nhds.mul hy)

lemma middle_eq (a c : Pt) {d : ℝ} (hd : 0 < d) (p : Pt) :
    (a.2-c.2) + (a.1-c.1)*p.1 + d * rescaleY a d p = offsetY c p := by
  rw [rescaleY,mul_div_cancel₀ _ hd.ne']
  unfold offsetY lineHeight
  ring

end
end BLBC.Sweep.Layers

