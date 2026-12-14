import BLBC.Section6.Matrix

/-!
# Incidences under an invertible projective map on a positive chart
-/
namespace BLBC.Sweep
open Matrix Finset Set Classical
noncomputable section

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

structure ChartOn (Q : Finset Pt) (M : Mat) (d : Pt → ℝ) (f : Pt → Pt) : Prop where
  unit : IsUnit M.det
  pos : ∀ p ∈ Q, 0 < d p
  coord : ∀ p ∈ Q, M *ᵥ hom p = d p • hom (f p)
  inj : InjOn f (Q : Set Pt)

theorem Stage.Valid.chart {s : Stage} (hs : s.Valid) {A Q : Finset Pt}
    (hQ : Q ⊆ A) (h : ∀ p ∈ Q, X A p ∈ Icc s.a s.c) {v : ℝ} (hv : 0 < v) :
    ChartOn Q (s.matrix (axis A) v) (fun p => s.denom (X A p)) (s.transform A v) :=
  ⟨hs.invertible _ hv,fun p hp => hs.denom_pos (h p hp),fun p hp => hs.hom_transform (h p hp) v,
    fun p hp q hq => hs.transform_inj A v (x₁ := p) (x₂ := q) ⟨hQ hp,h p hp⟩ ⟨hQ hq,h q hq⟩⟩

lemma hom_segment {M : Mat} {i j k i' j' k' : Pt} {a b c : ℝ}
    (hi : M *ᵥ hom i = a • hom i') (hj : M *ᵥ hom j = b • hom j')
    (hk : M *ᵥ hom k = c • hom k') (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : k ∈ openSegment ℝ i j) : k' ∈ openSegment ℝ i' j' := by
  obtain ⟨u,v,hu,hv,he,hk'⟩ := h
  have hh : hom k = u • hom i + v • hom j := by
    rw [← hk']
    funext r
    fin_cases r <;> simp [hom,he]
  rw [hh,mulVec_add,mulVec_smul,mulVec_smul,hi,hj,smul_smul,smul_smul] at hk
  have hh' (r : Fin 3) := congrFun hk r
  have hc' : u*a + v*b = c := by simpa [hom] using hh' 2
  refine ⟨u*a/c,v*b/c,div_pos (mul_pos hu ha) hc,div_pos (mul_pos hv hb) hc,?_,?_⟩
  · rw [← add_div,hc',div_self hc.ne']
  apply Prod.ext
  · have h₀ := hh' 0
    simp [hom] at h₀
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    field_simp
    linarith only [h₀]
  · have h₁ := hh' 1
    simp [hom] at h₁
    simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    field_simp
    linarith only [h₁]

variable {Q : Finset Pt} {M : Mat} {d : Pt → ℝ} {f : Pt → Pt} {p i j k : Pt}

lemma ChartOn.inv_coord (h : ChartOn Q M d f) (hp : p ∈ Q) :
    M⁻¹ *ᵥ hom (f p) = (d p)⁻¹ • hom p := by
  have he := congrArg (fun v => M⁻¹ *ᵥ v) (h.coord p hp)
  change M⁻¹ *ᵥ (M *ᵥ hom p) = M⁻¹ *ᵥ (d p • hom (f p)) at he
  rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ h.unit,one_mulVec,mulVec_smul] at he
  rw [he,inv_smul_smul₀ (h.pos p hp).ne']

lemma ChartOn.segment (h : ChartOn Q M d f) (hi : i ∈ Q) (hj : j ∈ Q) (hk : k ∈ Q) :
    f k ∈ openSegment ℝ (f i) (f j) ↔ k ∈ openSegment ℝ i j :=
  ⟨hom_segment (h.inv_coord hi) (h.inv_coord hj) (h.inv_coord hk)
    (inv_pos.mpr (h.pos _ hi)) (inv_pos.mpr (h.pos _ hj)) (inv_pos.mpr (h.pos _ hk)),
    hom_segment (h.coord _ hi) (h.coord _ hj) (h.coord _ hk) (h.pos _ hi) (h.pos _ hj) (h.pos _ hk)⟩

lemma ChartOn.det_zero (h : ChartOn Q M d f) (hi : i ∈ Q) (hj : j ∈ Q) (hk : k ∈ Q)
    (he : det2 (f j - f i) (f k - f i) = 0) : det2 (j-i) (k-i) = 0 := by
  have hh := det3_mulVec M (hom i) (hom j) (hom k)
  rw [h.coord _ hi,h.coord _ hj,h.coord _ hk,det3_smul,det3_hom,det3_hom,he,mul_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (isUnit_iff_ne_zero.mp h.unit)

end
end BLBC.Sweep
