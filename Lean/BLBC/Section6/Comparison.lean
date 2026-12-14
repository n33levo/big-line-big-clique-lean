import BLBC.Section6.Witness
import BLBC.Section6.Diagonal

/-!
# Strict height comparisons in a neighborhood of each typical rank
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset BoundedContinuousFunction
noncomputable section

lemma new_label {A : Finset Pt} {l l' : Pt} {i : Probe} {ε : ℝ}
    (hε : 0 < (A.card:ℝ)*ε) (h : 0 < changeCount A l l' (probe i) ε) :
    ∃ k ∈ A, R A k ∈ tsupport (⇑(probe i)) ∧ lineHeight l (X A k) < lineHeight l' (X A k) := by
  have hlt := sub_pos.mp ((div_pos_iff_of_pos_right hε).mp h)
  by_contra! hn
  apply hlt.not_ge
  unfold cutSum belowCut
  rw [sum_filter,sum_filter]
  apply sum_le_sum
  intro k hk
  by_cases hzero : probe i (R A k) = 0
  · simp [hzero]
  have hsup : R A k ∈ tsupport (⇑(probe i)) :=
    subset_closure (show R A k ∈ Function.support (⇑(probe i)) from hzero)
  have he := hn k hk hsup
  by_cases hy : k.2 < lineHeight l' (X A k)
  · rw [ite_eq_left hy,ite_eq_left (hy.trans_le he)]
  · rw [ite_eq_right hy]
    split
    · exact (probe_mem _ _).1
    · exact le_rfl

lemma between_heights {u v r : ℝ} {l l' : Pt} (hu : u < r) (hv : r < v)
    (hl : lineHeight l u < lineHeight l' u) (hr : lineHeight l v < lineHeight l' v) :
    lineHeight l r < lineHeight l' r := by
  have hp := add_pos (mul_pos (sub_pos.mpr hv) (sub_pos.mpr hl))
    (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hr))
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (hu.trans hv).le)
  unfold lineHeight at *
  linarith only [hp]

lemma separated {x : ℝ} {i k : Probe}
    (hi : tsupport (⇑(probe i)) ⊆ Set.Iio x) (hk : tsupport (⇑(probe k)) ⊆ Set.Ioi x) :
    ∃ a b, a < x ∧ x < b ∧ tsupport (⇑(probe i)) ⊆ Set.Iic a ∧
      tsupport (⇑(probe k)) ⊆ Set.Ici b := by
  have h₁ : (tsupport (⇑(probe i)))ᶜ ∈ 𝓝 x :=
    (isClosed_tsupport _).isOpen_compl.mem_nhds (fun h => (lt_irrefl x) (hi h))
  have h₂ : (tsupport (⇑(probe k)))ᶜ ∈ 𝓝 x :=
    (isClosed_tsupport _).isOpen_compl.mem_nhds (fun h => (lt_irrefl x) (hk h))
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem h₁ h₂)
  refine ⟨a,b,ha,hb,?_,?_⟩
  · intro t ht
    exact le_of_not_gt fun h => (hs ⟨h,lt_trans (hi ht) hb⟩).1 ht
  · intro t ht
    exact le_of_not_gt fun h => (hs ⟨lt_trans ha (hk ht),h⟩).2 ht

def HigherNear (A : ℕ → Finset Pt) (l l' : ℕ → Pt) (x : ℝ) : Prop :=
  ∃ a b, a < x ∧ x < b ∧ ∀ᶠ j in atTop, ∀ k ∈ A j, R (A j) k ∈ Set.Ioo a b →
    lineHeight (l j) (X (A j) k) < lineHeight (l' j) (X (A j) k)

theorem compare_near {P : Measure Pt} {x : ℝ} (hx : Typical P x)
    {v : Pt} (hv : 0 < dot (direction P x) v)
    {A : ℕ → Finset Pt} {ε : ℕ → ℝ} {l l' : ℕ → Pt}
    (hs : Tendsto (fun j => (A j).card * ε j) atTop atTop)
    (ht : ∀ i, Tendsto (fun j => changeCount (A j) (l j) (l' j) (probe i) (ε j)) atTop
      (𝓝 (dot (vectorIntegral (derivative P) (probe i)) v))) : HigherNear A l l' x := by
  obtain ⟨⟨i,hi,h₁⟩,⟨k,hk,h₂⟩⟩ := hx.witness hv
  obtain ⟨a,b,ha,hb,hl,hr⟩ := separated hi hk
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [hs.eventually (eventually_gt_atTop 0),(ht i).eventually_const_lt h₁,
    (ht k).eventually_const_lt h₂] with j hε h₁' h₂' p hp h
  obtain ⟨u,hu,hsu,hu'⟩ := new_label hε h₁'
  obtain ⟨v,hv,hsv,hv'⟩ := new_label hε h₂'
  exact between_heights ((R_strict_iff hu hp).mp (lt_of_le_of_lt (hl hsu) h.1))
    ((R_strict_iff hp hv).mp (h.2.trans_le (hr hsv))) hu' hv'

theorem HigherNear.along {A : ℕ → Finset Pt} {l l' : ℕ → Pt} {x : ℝ}
    (hc : HigherNear A l l' x) {p : ℕ → Pt} (hp : ∀ᶠ n in atTop, p n ∈ A n)
    (ht : Tendsto (fun n => R (A n) (p n)) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, lineHeight (l n) (X (A n) (p n)) < lineHeight (l' n) (X (A n) (p n)) := by
  obtain ⟨_,_,ha,hb,h⟩ := hc
  filter_upwards [hp,ht.eventually (Ioo_mem_nhds ha hb),h] with n hn hr hc'
  exact hc' _ hn hr

end
end BLBC.Sweep
