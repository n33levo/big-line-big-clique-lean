import BLBC.Section6.Chart

/-!
# Uniform error for the transformed cuts, including the moving edges
-/
namespace BLBC.Sweep
open Filter Topology Set
noncomputable section

def linearCut (k : Param) (t : ℝ) := (1-t)*(k.1:ℝ)+t*(k.2:ℝ)

lemma interpolate_lt {a b c t : ℝ} (ha : a < c) (hb : b < c) (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t)*a + t*b < c := by
  have h := mul_le_mul_of_nonneg_left hb.le ht.1
  rcases ht.2.eq_or_lt with he|he
  · simpa [he] using hb
  have h' := mul_lt_mul_of_pos_left ha (sub_pos.mpr he)
  linarith

lemma interpolate_abs {a b c t : ℝ} (ha : |a| < c) (hb : |b| < c) (ht : t ∈ Icc (0:ℝ) 1) :
    |(1-t)*a + t*b| < c := by
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  exact interpolate_lt ha hb ht

variable {S : ℕ → Stage}

theorem OrdinalLimits.uniform (ho : OrdinalLimits S) (hv : ∀ᶠ n in atTop, (S n).Valid)
    (k : Param) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ u ∈ Icc (S n).a (S n).c,
      |(S n).plot u k - linearCut k ((S n).horiz u)| < δ := by
  have hl : Tendsto (fun n => 2 * (S n).leftVal k) atTop (𝓝 (k.1:ℝ)) := by
    have h := (ho k).1.const_mul 2
    rwa [show 2*((k.1:ℝ)/2) = k.1 by ring] at h
  have hr : Tendsto (fun n => 2 * (S n).rightVal k) atTop (𝓝 (k.2:ℝ)) := by
    have h := (ho k).2.const_mul 2
    rwa [show 2*((k.2:ℝ)/2) = k.2 by ring] at h
  filter_upwards [hv,Metric.tendsto_nhds.mp hl δ hd,Metric.tendsto_nhds.mp hr δ hd]
    with n hn ha hb u hu
  rw [Real.dist_eq] at ha hb
  rw [hn.plot_eq hu,linearCut]
  convert interpolate_abs ha hb (hn.horiz_mem hu) using 2
  ring

def level (q : ℚ) : Param := (q,q)
def threshold (q : ℚ) : Param := (q,q-1)

@[simp] lemma linearCut_level (q : ℚ) (v : ℝ) : linearCut (level q) v = q := by
  simp [linearCut,level]
  ring

@[simp] lemma linearCut_threshold (q : ℚ) (v : ℝ) :
    linearCut (threshold q) v = (q:ℝ) - v := by
  simp [linearCut,threshold]
  ring

lemma OrdinalLimits.uniform_level (ho : OrdinalLimits S) (hv : ∀ᶠ n in atTop, (S n).Valid)
    (q : ℚ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ u ∈ Icc (S n).a (S n).c, |(S n).plot u (level q) - q| < δ := by
  simpa only [linearCut_level] using ho.uniform hv (level q) hd

end
end BLBC.Sweep
