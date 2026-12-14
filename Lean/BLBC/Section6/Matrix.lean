import BLBC.Section6.Chart

/-!
# An invertible projective matrix in the original affine coordinates
-/
namespace BLBC.Sweep.Stage
open Matrix Set
noncomputable section

/-- The shear is included in the matrix. The optional positive vertical
factor allows the final point set to fit inside the unit square. -/
def matrix (s : Stage) (t c₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := s.c-s.b
  let e := s.b-s.a
  let m := c₀ * s.scale
  let l := s.cuts 0
  !![d, d*t, -d*s.a;
     -m*l.1, m*(1-l.1*t), -m*l.2;
     d-e, (d-e)*t, s.c*e-s.a*d]

def transform (s : Stage) (A : Finset Pt) (c₀ : ℝ) (p : Pt) : Pt :=
  (s.horiz (X A p), c₀ * s.vert (X A p) p.2)

lemma matrix_det (s : Stage) (t c₀ : ℝ) :
    (s.matrix t c₀).det = (c₀ * s.scale) * (s.c-s.b) * (s.b-s.a) * (s.c-s.a) := by
  simp [matrix,det_fin_three]
  ring

variable {s : Stage} {c₀ : ℝ} {A : Finset Pt} {p : Pt}

lemma Valid.invertible (hs : s.Valid) (t : ℝ) (hpos : 0 < c₀) :
    IsUnit (s.matrix t c₀).det := by
  rw [matrix_det,isUnit_iff_ne_zero]
  exact (mul_pos (mul_pos (mul_pos (mul_pos hpos hs.scale_pos) (sub_pos.mpr hs.2.1))
    (sub_pos.mpr hs.1)) (sub_pos.mpr (hs.1.trans hs.2.1))).ne'

lemma Valid.hom_transform (hs : s.Valid) (hu : X A p ∈ Icc s.a s.c) (c₀ : ℝ) :
    s.matrix (axis A) c₀ *ᵥ hom p = s.denom (X A p) • hom (s.transform A c₀ p) := by
  have hd := hs.denom_pos hu
  funext k
  fin_cases k <;> simp [matrix,hom,transform,horiz,vert,lineHeight,mulVec,dotProduct,Fin.sum_univ_three]
  all_goals
    field_simp
    simp only [denom, X, sh]
    ring

lemma Valid.transform_inj (hs : s.Valid) (A : Finset Pt) (c₀ : ℝ) :
    InjOn (s.transform A c₀) {p | p ∈ A ∧ X A p ∈ Icc s.a s.c} := by
  intro i hi j hj he
  exact X_inj hi.1 hj.1 (hs.horiz_strict.injOn hi.2 hj.2 (congrArg Prod.fst he))

end
end BLBC.Sweep.Stage
