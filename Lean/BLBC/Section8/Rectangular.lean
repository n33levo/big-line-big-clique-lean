import BLBC.Section8.Expectation
import BLBC.Section8.Diagonal

/-!
# Spatial averages without an ergodicity hypothesis
-/
namespace BLBC.Sweep.Spatial
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 550000

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {τ : Site → Ω → Ω} (ht : ∀ g, MeasurePreserving (τ g) μ μ)
  (hz : ∀ x, τ 0 x = x) (ha : ∀ i j x, τ i (τ j x) = τ (i+j) x)

def row (τ : Site → Ω → Ω) (i : Site) (n : ℕ) (f : Ω → ℝ) (x : Ω) :=
  (n:ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (τ (k • i) x)

def rect (τ : Site → Ω → Ω) (a b : ℕ) (g : Site) (f : Ω → ℝ) (x : Ω) :=
  (a:ℝ)⁻¹ * ((b:ℝ)⁻¹ * ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
    f (τ (g + ((i:ℤ),(j:ℤ))) x))

omit mΩ in
include ha in
lemma rows_eq (a b : ℕ) (g : Site) (f : Ω → ℝ) (x : Ω) :
    row τ east a (row τ north b f) (τ g x) = rect τ a b g f x := by
  have he (i j : ℕ) : j • north + (i • east + g) = g + ((i:ℤ),(j:ℤ)) := by
    ext <;> simp [north,east,add_comm]
  simp only [row,rect,ha,he,Finset.mul_sum]

lemma op_ae (g : Site) {y : Lp ℝ 1 μ} {f : Ω → ℝ} (hf : ⇑y =ᵐ[μ] f) :
    ⇑(op ht g y) =ᵐ[μ] f ∘ τ g :=
  (Lp.coeFn_compMeasurePreserving y (ht g)).trans ((ht g).quasiMeasurePreserving.ae hf)

include hz ha in
lemma avg_ae (g : Site) (n : ℕ) {y : Lp ℝ 1 μ} {f : Ω → ℝ} (hf : ⇑y =ᵐ[μ] f) :
    ⇑(avg (op ht g) n y) =ᵐ[μ] row τ g n f := by
  simp only [avg,birkhoffAverage,birkhoffSum,id_eq,op_iterate ht hz ha]
  let F := fun k : ℕ => op ht (k • g) y
  have he := Lp.coeFn_smul (n:ℝ)⁻¹ (∑ k ∈ Finset.range n, F k)
  have he' := Lp.coeFn_finsetSum (Finset.range n) F
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ, F k x = f (τ (k • g) x) :=
    ae_all_iff.mpr fun k => op_ae ht _ hf
  filter_upwards [he,he',hall] with x h h' hx
  change (((n:ℝ)⁻¹ • ∑ k ∈ Finset.range n, F k) : Lp ℝ 1 μ) x = _
  rw [h,Pi.smul_apply,h',Finset.sum_apply,row,smul_eq_mul]
  exact congrArg _ (sum_congr rfl fun k _ => hx k)

include hz ha in
lemma block_ae (a b : ℕ) (g : Site) {y : Lp ℝ 1 μ} {f : Ω → ℝ} (hf : ⇑y =ᵐ[μ] f) :
    ⇑(block ht a b g y) =ᵐ[μ] rect τ a b g f :=
  (op_ae ht g (avg_ae ht hz ha east a (avg_ae ht hz ha north b hf))).trans
    (.of_forall (rows_eq ha a b g f))

include ht hz ha in
theorem rect_in_measure [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    {a b : ℕ → ℕ} (g : ℕ → Site) (ha' : Tendsto a atTop atTop) (hb' : Tendsto b atTop atTop) :
    TendstoInMeasure μ (fun n => rect τ (a n) (b n) (g n) f) atTop μ[f | invariant τ] := by
  obtain ⟨y,he,hl⟩ := block_condExp ht hz ha (hf.toL1 f)
  exact (tendstoInMeasure_of_tendsto_Lp (hl a b g ha' hb')).congr
    (fun n => block_ae ht hz ha _ _ _ hf.coeFn_toL1) (he.trans (condExp_congr_ae hf.coeFn_toL1))

include ht hz ha in
theorem averaging [IsProbabilityMeasure μ] {ι : Type} [Countable ι]
    (f : ι → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (a b : ι → ℕ → ℕ) (g : ι → ℕ → Site)
    (ha' : ∀ i, Tendsto (a i) atTop atTop) (hb' : ∀ i, Tendsto (b i) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, ∀ i,
      Tendsto (fun n => rect τ (a i (φ n)) (b i (φ n)) (g i (φ n)) (f i) x)
        atTop (𝓝 (μ[f i | invariant τ] x)) :=
  diagonal fun i => rect_in_measure ht hz ha (hf i) (g i) (ha' i) (hb' i)

end
end BLBC.Sweep.Spatial

