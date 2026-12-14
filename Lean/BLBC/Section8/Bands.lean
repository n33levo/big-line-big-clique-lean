import BLBC.Section8.Spatial
import BLBC.Section4.Lower

/-!
# Localizing the anchor estimate at physical positions

Group partners separately by sweep progress and actual abscissa.
Progress controls both coordinates of the rescaled physical site.
The two independent mesh sizes allow passage to the local limit
with a bounded spatial margin and a fixed test tolerance.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


variable {P : Finset Pt} {i j k : Pt} {m p K : ℕ}

def tag (P : Finset Pt) (m p : ℕ) (i j : Pt) :=
  (bin m (progress P i (slope P i j)),bin p (X P j))

def band (P : Finset Pt) (m p : ℕ) (i : Pt) (r : ℕ × ℕ) :=
  (partners P i).filter fun j => tag P m p i j = r

def tags (m p : ℕ) := Finset.range (m+1) ×ˢ Finset.range (p+1)

def divisions (P : Finset Pt) (K : ℕ) := P.card/K+1


lemma origin_under (P : Finset Pt) (i j : Pt) :
    Second.origin P i j = Second.point P (under P i (slope P i j)) := by
  apply Second.point_eq
  intro k hk
  simp [below,under,hk]


private lemma mix_min_max {u v x y z : ℝ} (hu : 0 < u) (hv : 0 < v)
    (he : (u + v) * z = u*x + v*y) :
    min x y ≤ z ∧ z ≤ max x y := by
  constructor
  · apply le_of_mul_le_mul_left _ (add_pos hu hv)
    rw [he,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu.le)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hv.le)
  · apply le_of_mul_le_mul_left _ (add_pos hu hv)
    rw [he,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu.le)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hv.le)

private lemma mono_mid {x y z : ℝ} {f : ℝ → ℕ} (hf : Monotone f)
    (h : min x y ≤ z ∧ z ≤ max x y) (he : f x = f y) : f z = f x := by
  have hl := hf h.1
  have hr := hf h.2
  rw [hf.map_min,he,min_self] at hl
  rw [hf.map_max,he,max_self] at hr
  exact (le_antisymm hr hl).trans he.symm

lemma band_closed (P : Finset Pt) (m p : ℕ) (i : Pt) (r : ℕ × ℕ) :
    BlockerClosed P (band P m p i r) := by
  refine ⟨(filter_subset _ _).trans (filter_subset _ _),?_⟩
  intro j hj k hk l hl hseg
  obtain ⟨hj,ej⟩ := mem_filter.mp hj
  obtain ⟨hk,ek⟩ := mem_filter.mp hk
  obtain ⟨hj,hx⟩ := mem_filter.mp hj
  obtain ⟨hk,hy⟩ := mem_filter.mp hk
  obtain ⟨t,ht,ht',hpos⟩ := mem_openSegment_iff'.mp hseg
  have hmix : (1-t+t)*X P l = (1-t)*X P j + t*X P k := by
    rw [hpos,X_mix]; ring
  have hxb := mix_min_max (sub_pos.mpr ht') ht hmix
  have hx' := (lt_min hx hy).trans_le hxb.1
  have hs (p : Pt) (h : X P i < X P p) : (X P p - X P i)*slope P i p = p.2-i.2 :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')
  have hs' : ((1-t)*(X P j-X P i) + t*(X P k-X P i))*slope P i l =
      (1-t)*(X P j-X P i)*slope P i j + t*(X P k-X P i)*slope P i k := by
    rw [show (1-t)*(X P j-X P i) + t*(X P k-X P i) = X P l-X P i by
      rw [hpos,X_mix];ring,hs l hx',mul_assoc,hs j hx,mul_assoc,hs k hy,hpos]
    simp only [Prod.snd_add, Prod.smul_snd,smul_eq_mul]
    ring
  have hsb := mix_min_max (mul_pos (sub_pos.mpr ht') (sub_pos.mpr hx))
    (mul_pos ht (sub_pos.mpr hy)) hs'
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj (ej.trans ek.symm)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hx'⟩,
    (Prod.ext (mono_mid ((bin_mono m).comp (progress_mono P i)) hsb e₁)
      (mono_mid (bin_mono p) hxb e₂)).trans ej⟩

end
end BLBC.Sweep.Local
