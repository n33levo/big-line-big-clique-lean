import BLBC.Section7.Parameters

/-!
# Global uniqueness of the parameter above an interior prefix
-/
namespace BLBC.Sweep.Second
open MeasureTheory Filter Topology Set
noncomputable section

lemma clip_strict {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (h : x ≠ y) :
    0 < (y-x)*(clip y - clip x) := by
  rw [clip_eq (Ioo_subset_Icc_self hx)]
  rcases lt_or_gt_of_ne h with h|h
  · exact mul_pos (sub_pos.mpr h)
      (sub_pos.mpr (lt_min (h.trans_le (le_max_left _ _)) hx.2))
  · have hy : clip y < x := lt_of_le_of_lt (min_le_left _ _) (max_lt h hx.1)
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr hy)

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] {p q : Pt}

lemma dot_difference (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (p q : Pt) :
    dot (q-p) (Φ ξ q - Φ ξ p) =
      ∫ x, (line q x - line p x) * (clip (line q x) - clip (line p x)) ∂ξ := by
  let f := fun x => clip (line q x) - clip (line p x)
  have hc (u : Pt) := clip.continuous.comp (line_cont u)
  have hi (u : Pt) : Integrable (fun x => clip (line u x)) ξ := integrable_on_unit hξ (hc u)
  have hi' (u : Pt) : Integrable (fun x => x * clip (line u x)) ξ :=
    integrable_on_unit hξ (continuous_id.mul (hc u))
  have hf : Integrable f ξ := (hi q).sub (hi p)
  let g := fun x => x * clip (line q x) - x * clip (line p x)
  have hg : Integrable g ξ := (hi' q).sub (hi' p)
  simp only [dot,Prod.fst_sub,Prod.snd_sub,Φ]
  rw [← integral_sub (hi q) (hi p),← integral_sub (hi' q) (hi' p),
    ← integral_const_mul _ f,← integral_const_mul _ g,
    ← integral_add (hf.const_mul _) (hg.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  unfold f g line
  ring

lemma positive_difference [NullSingletonClass ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (hp : p ∈ domain) (he : p ≠ q) : 0 < dot (q-p) (Φ ξ q - Φ ξ p) := by
  rw [dot_difference hξ]
  have hi := clip.continuous.comp (line_cont p)
  have hj := clip.continuous.comp (line_cont q)
  apply positive_integral (integrable_on_unit hξ (((line_cont q).sub (line_cont p)).mul (hj.sub hi)))
  filter_upwards [hξ,line_ne he] with x hx hn
  exact clip_strict (hp _ hx) hn

theorem unique [NullSingletonClass ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (hp : p ∈ domain) (he : Φ ξ q = linear ξ p) : q = p := by
  by_contra hn
  have h := positive_difference hξ hp (Ne.symm hn)
  rw [interior_linear hξ hp,he,sub_self] at h
  simp [dot] at h

theorem preimage [NullSingletonClass ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (q : Pt) :
    Φ ξ q ∈ linear ξ '' domain ↔ q ∈ domain := by
  constructor
  · rintro ⟨p,hp,he⟩
    exact (unique hξ hp he.symm).symm ▸ hp
  · exact fun h => ⟨q,h,(interior_linear hξ h).symm⟩

end
end BLBC.Sweep.Second
