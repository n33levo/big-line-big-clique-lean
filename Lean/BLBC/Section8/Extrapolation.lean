import BLBC.Section8.FixedColumns

/-!
# Affine extrapolation and orientation on the whole line

Comparison of signs for all rational parameters forces two linear
forms to be positively proportional. The proportionality is read
off at one fixed parameter on which the extrapolated form is constant.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


def leftCoeff (_x z y : ℝ) (r : ℝ) := (y-r)/(y-z)
def rightCoeff (x z _y : ℝ) (r : ℝ) := (r-x)/(z-x)

def heightLimit (x z y r : ℝ) (u v : ℝ) :=
  leftCoeff x z y r * u + rightCoeff x z y r * v

variable {P : Measure Pt} {l : CutFamily} {x z y r : ℝ}

lemma extrapolate (hx : x < z) (hy : z < y) (l : CutFamily) (n : ℕ) (k : Param) (r : ℝ) :
    let s := fixedStage l x z y n
    s.delta k r / s.spanD =
      leftCoeff x z y r * s.leftVal k + rightCoeff x z y r * s.rightVal k := by
  intro s
  have hγ : 1 - s.γ = (y-z)/(y-x) := by
    change 1 - (z-x)/(y-x) = _
    have he := sub_pos.mpr (hx.trans hy)
    field_simp
    ring
  rw [Stage.leftVal,Stage.rightVal,hγ]
  have hz := sub_pos.mpr hx
  have hy' := sub_pos.mpr hy
  have hyx := sub_pos.mpr (hx.trans hy)
  simp only [s,fixedStage,Stage.γ,leftCoeff,rightCoeff,Stage.delta,lineHeight,div_eq_mul_inv]
  field_simp
  ring

lemma extrapolated_limit (hc : ColumnRanks P x z y) (ho : comparesAt l P x z y)
    (r : ℝ) (k : Param) :
    Tendsto (fun n => (fixedStage l x z y n).delta k r / (fixedStage l x z y n).spanD)
      atTop (𝓝 (heightLimit x z y r k.1 k.2 / 2)) := by
  obtain ⟨hl,hr⟩ := (fixed_ordinal hc ho).2 k
  have h := (hl.const_mul (leftCoeff x z y r)).add (hr.const_mul (rightCoeff x z y r))
  rw [show leftCoeff x z y r * ((k.1:ℝ)/2) + rightCoeff x z y r * ((k.2:ℝ)/2) =
    heightLimit x z y r k.1 k.2 / 2 by unfold heightLimit; ring] at h
  exact h.congr' (.of_forall fun n => (extrapolate hc.1.2.1 hc.1.2.2.1 l n k r).symm)

lemma sign_test (hc : ColumnRanks P x z y) (ho : comparesAt l P x z y)
    (hr : Typical P r) (a b : ℚ) :
    0 ≤ (coeffL (direction P z) (direction P y) (direction P r) * a +
         coeffR (direction P x) (direction P z) (direction P r) * b) *
      heightLimit x z y r a b := by
  let f := fun k : Param => dot (direction P r) (Sweep.move P x z y k)
  have he : f 0 = 0 := by simp [f,Sweep.move,dot_cut]
  have e : f (a,b) = _ := dot_cut _ _ _ _ (a:ℝ) (b:ℝ)
  rw [← e]
  have ht := extrapolated_limit hc ho r (a,b)
  have hv := (fixed_ordinal hc ho).1
  rcases lt_trichotomy (f (a,b)) 0 with h|h|h
  · apply mul_nonneg_of_nonpos_of_nonpos h.le
    suffices heightLimit x z y r a b / 2 ≤ 0 by linarith
    apply le_of_tendsto ht
    filter_upwards [hv,ho r hr (a,b) 0 (h.trans_eq he.symm)] with n hn he'
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he'.le) hn.2.2.le
  · rw [h,zero_mul]
  · apply mul_nonneg h.le
    suffices 0 ≤ heightLimit x z y r a b / 2 by linarith
    apply ge_of_tendsto ht
    filter_upwards [hv,ho r hr 0 (a,b) (he.trans_lt h)] with n hn he'
    exact div_nonneg (sub_nonneg.mpr he'.le) hn.2.2.le

lemma extend_signs {a b c d : ℝ}
    (h : ∀ u v : ℚ, 0 ≤ (a*u+b*v)*(c*u+d*v)) :
    ∀ u v : ℝ, 0 ≤ (a*u+b*v)*(c*u+d*v) := by
  intro u v
  refine Rat.denseRange_cast.induction_on u (p := fun x => 0 ≤ (a*x+b*v)*(c*x+d*v))
    (isClosed_le continuous_const (by fun_prop)) (fun i => ?_)
  exact Rat.denseRange_cast.induction_on v
    (p := fun y => 0 ≤ (a*(i:ℝ)+b*y)*(c*(i:ℝ)+d*y))
    (isClosed_le continuous_const (by fun_prop)) (h i)

lemma oriented_forms {a b c d t u v : ℝ}
    (h : ∀ i j : ℚ, 0 ≤ (a*i+b*j)*(c*i+d*j))
    (ht : 0 < t) (he : c*u+d*v = t) :
    let s := (a*u+b*v)/t
    0 ≤ s ∧ a = s*c ∧ b = s*d := by
  have ha := extend_signs h
  have h₀ := ha (b+d) (-(a+c))
  have hd : a*d = b*c := by
    nlinarith only [h₀,sq_nonneg (a*d-b*c)]
  have hp := ha u v
  rw [he] at hp
  refine ⟨div_nonneg (nonneg_of_mul_nonneg_left hp ht) ht.le,?_,?_⟩
  · field_simp
    linear_combination -a * he + v * hd
  · field_simp
    linear_combination -b * he - u * hd

end
end BLBC.Sweep.Local

