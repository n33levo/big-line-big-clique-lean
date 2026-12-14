import Manuscript.Density

/-! The partner measure at a fixed atom and the single direction w
chosen by Fubini on page 11. The factor ρ{a} is absorbed into the row. -/
namespace BLBC.Sweep.Manuscript.Atoms
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 3000
variable {P : Measure Pt} [IsFiniteMeasure P] {T : Measure Triple} [IsFiniteMeasure T]
    {B L : ℝ≥0} {a s w : ℝ} {ρ : Measure ℝ} [IsFiniteMeasure ρ] {b : ℝ → Pt}

def row (ρ : Measure ℝ) (b : ℝ → Pt) (a y : ℝ) := det2 (V ρ b {a}) (b y)

lemma row_eq (ρ : Measure ℝ) (b : ℝ → Pt) (a y : ℝ) :
    row ρ b a y = ρ.real {a} * det2 (b a) (b y) := by
  have e : V ρ b {a} = ρ.real {a} • b a := by
    unfold V
    rw [← setIntegral_const]
    exact setIntegral_congr_fun (measurableSet_singleton _) fun x hx =>
      congrArg b (mem_singleton_iff.mp hx)
  rw [row,e]
  simp only [det2,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma row_int (h : Polar P ρ b) (a) : Integrable (row ρ b a) ρ :=
  (h.integrable.snd.const_mul _).sub (h.integrable.fst.const_mul _)

theorem row_mass (h : Polar P ρ b) (ho : ∀ᵐ p ∂P, p.1 < p.2)
    {E : Set ℝ} (he : MeasurableSet E) (ha : E ⊆ Ioi a) :
    (∫ y in E, row ρ b a y ∂ρ) = P.real ({a} ×ˢ E) := by
  have hz : P.real (E ×ˢ {a}) = 0 := by
    apply real_zero_ae
    filter_upwards [ho] with p hp he
    exact hp.not_gt ((mem_singleton_iff.mp he.2).trans_lt (ha he.1))
  have he' := h.rect {a} E (measurableSet_singleton _) he
  rw [hz,sub_zero] at he'
  rw [he']
  unfold row det2
  rw [integral_sub (h.integrable.snd.const_mul _).integrableOn
      (h.integrable.fst.const_mul _).integrableOn,integral_const_mul,integral_const_mul,
      ← snd_integral h.integrable.integrableOn,← fst_integral h.integrable.integrableOn]
  rfl

lemma row_nonneg (h : Polar P ρ b) (ho : ∀ᵐ p ∂P, p.1 < p.2) (a : ℝ) :
    ∀ᵐ y ∂ρ, a < y → 0 ≤ row ρ b a y := by
  apply (ae_restrict_iff' measurableSet_Ioi).mp
  apply ae_nonneg_of_forall_setIntegral_nonneg (row_int h a).integrableOn
  intro S hs _
  rw [Measure.restrict_restrict hs,row_mass h ho (hs.inter measurableSet_Ioi)
    Set.inter_subset_right]
  exact measureReal_nonneg

theorem witness (h : Polar P ρ b) (ho : ∀ᵐ p ∂P, p.1 < p.2)
    (has : a ≤ s) (hv : s < w) (hw : 0 < P.real ({a} ×ˢ Ioi w)) :
    ∃ y, s < y ∧ 0 < row ρ b a y ∧ ∀ᵐ x ∂ρ, x < y → 0 ≤ det2 (b x) (b y) := by
  have hg : ∀ᵐ y ∂ρ, ∀ᵐ x ∂ρ, x < y → 0 ≤ det2 (b x) (b y) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (nonnegative h ho))
  rw [← row_mass h ho measurableSet_Ioi (Ioi_subset_Ioi (has.trans hv.le))] at hw
  by_contra hn
  apply hw.not_ge
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_of_ae hg,ae_restrict_mem measurableSet_Ioi] with y hy hwy
  exact le_of_not_gt fun hpos => hn ⟨y,hv.trans hwy,hpos,hy⟩

end
end BLBC.Sweep.Manuscript.Atoms
