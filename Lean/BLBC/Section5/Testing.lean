import BLBC.Section5.Compact
import BLBC.Section5.Jacobian

/-!
# Testing the determinant formula on the finite sweep
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset BoundedContinuousFunction Classical
open scoped NNReal
noncomputable section

variable {P : Finset Pt} {p : Pt × Pt} {L : ℕ} {U V : Pt → ℝ} {f g : ℝ → ℝ}

lemma tile_interior_ae (hp : p ∈ pairs P) :
    ∀ᵐ x ∂volume, x ∈ tile P p.1 p.2 → x ∈ interior (tile P p.1 p.2) := by
  have hnull : volume (parametrization P p '' (square \ innerSquare)) = 0 := by
    rw [param_area hp,square_boundary,mul_zero]
  have hd : LinearMap.det (edges P p) ≠ 0 := by
    obtain ⟨hi,_,h⟩ := mem_pairs.mp hp
    have hn := card_pos.mpr ⟨_,hi⟩
    rw [det_edges]
    exact div_ne_zero (sub_ne_zero.mpr (R_strict hi h).ne') (by positivity)
  have ho : IsOpenMap (parametrization P p) :=
    (isOpenMap_add_left _).comp ((edges P p).isOpenMap_of_finiteDimensional
      ((edges P p).equivOfDetNeZero hd).surjective)
  have hi : IsOpen innerSquare := isOpen_Ioo.prod isOpen_Ioo
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  rw [tile_image hp]
  rintro ⟨u,hu,rfl⟩
  apply interior_maximal (Set.image_mono (show innerSquare ⊆ square from
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)) (ho _ hi)
  exact ⟨u,by by_contra h; exact hx ⟨u,⟨hu,h⟩,rfl⟩,rfl⟩

def wedge (f g : ℝ → ℝ) (x y : ℝ) : ℝ := f x * g y - f y * g x

lemma wedge_bound (f g : ℝ →ᵇ ℝ) (x y : ℝ) :
    |wedge f g x y| ≤ 2*‖f‖*‖g‖ := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,two_mul,add_mul]
  exact add_le_add
    (mul_le_mul (norm_coe_le_norm f x) (norm_coe_le_norm g y) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_coe_le_norm f y) (norm_coe_le_norm g x) (abs_nonneg _) (norm_nonneg _))

def wedgeTest (φ : Pt →ᵇ ℝ) (f g : ℝ →ᵇ ℝ) : PairMark →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x => φ x.1 * wedge f g x.2.1 x.2.2)
    (by unfold wedge; fun_prop) (‖φ‖*(2*‖f‖*‖g‖))
    (fun x => by
      rw [norm_mul]
      exact mul_le_mul (norm_coe_le_norm _ _) (wedge_bound _ _ _ _) (norm_nonneg _) (norm_nonneg _))

def quotient (P : Finset Pt) (f g : ℝ → ℝ) (p : Pt × Pt) :=
  wedge f g (R P p.1) (R P p.2) / (R P p.2 - R P p.1)

lemma extension_partials (he : Set.EqOn (potential P f) U (zonogon P))
    {x : Pt} (hx : x ∈ interior (tile P p.1 p.2)) :
    partials U x = partials (potential P f) x := by
  have h : U =ᶠ[𝓝 x] potential P f := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    obtain ⟨c,hc,rfl⟩ := hy
    exact (he ⟨_,hc.2.1,rfl⟩).symm
  simp only [partials,h.fderiv_eq]

lemma jac_sum (hn : 2 ≤ P.card)
    (he : Set.EqOn (potential P f) U (zonogon P))
    (he' : Set.EqOn (potential P g) V (zonogon P))
    (φ : Pt →ᵇ ℝ) (hs : tsupport (⇑φ) ⊆ zonogon P) :
    Jacobian.pairing φ U V =
      ∑ p ∈ pairs P, (∫ x in tile P p.1 p.2, φ x) * quotient P f g p := by
  let w := fun p : Pt × Pt => (tile P p.1 p.2).indicator
    (fun x => φ x * quotient P f g p)
  have hi : ∀ p ∈ pairs P, Integrable (w p) volume := by
    intro p hp
    exact ((φ.continuous.mul continuous_const).continuousOn.integrableOn_compact
      (tile_compact hp)).integrable_indicator (tile_compact hp).measurableSet
  have hall : ∀ᵐ x ∂volume, ∀ p ∈ pairs P, x ∈ tile P p.1 p.2 →
      x ∈ interior (tile P p.1 p.2) ∧ ∀ q : Pt × Pt, x ∈ tile P q.1 q.2 → p = q := by
    apply (ae_ball_iff (pairs P).countable_toSet).mpr
    intro p hp
    filter_upwards [tile_interior_ae hp,exclusive_ae hp] with x ha hb hx
    exact ⟨ha hx,hb hx⟩
  calc
    _ = ∫ x, ∑ p ∈ pairs P, w p x := by
      apply integral_congr_ae
      filter_upwards [hall] with x hx
      by_cases h : x ∈ zonogon P
      · obtain ⟨i,j,ht⟩ := (tiling hn _).mp h
        have hp := ht.choose_spec.1.1
        obtain ⟨hint,huniq⟩ := hx _ hp ht
        rw [sum_eq_single_of_mem (i,j) hp, extension_partials (p := (i,j)) he hint,
          extension_partials (p := (i,j)) he' hint,potential_det hint]
        · exact (Set.indicator_of_mem ht (fun x => φ x * quotient P f g (i,j))).symm
        intro q _ hne
        exact Set.indicator_of_notMem (fun hq => hne (huniq q hq).symm) _
      · rw [image_eq_zero_of_notMem_tsupport (fun h' => h (hs h')),zero_mul]
        exact (sum_eq_zero fun q _ => Set.indicator_of_notMem
          (fun hq => h ((tiling hn _).mpr ⟨q.1,q.2,hq⟩)) _).symm
    _ = _ := by
      rw [integral_finsetSum _ hi]
      apply sum_congr rfl
      intro p hp
      rw [← integral_mul_const,← integral_indicator (tile_compact hp).measurableSet]

lemma wedge_sum (P : Finset Pt) (φ : Pt →ᵇ ℝ) (f g : ℝ →ᵇ ℝ) :
    (∫ x, wedgeTest φ f g x ∂(M P)) =
      ∑ p ∈ pairs P, (∫ _ in tile P p.1 p.2, φ (base P p.1 p.2)) * quotient P f g p := by
  rw [M,sample_integral,sum_div]
  apply sum_congr rfl
  intro p hp
  have hne := sub_ne_zero.mpr (R_strict (mem_pairs.mp hp).1 (mem_pairs.mp hp).2.2).ne'
  change φ (base P p.1 p.2) * wedge f g (R P p.1) (R P p.2) / _ = _
  rw [setIntegral_const,smul_eq_mul,tile_area hp,quotient]
  field_simp

lemma wedge_error (hn : 2 ≤ P.card) (hL : LineBound P L) (φ : Pt →ᵇ ℝ)
    (hs : tsupport (⇑φ) ⊆ zonogon P) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (f g : ℝ →ᵇ ℝ) (he : Set.EqOn (potential P f) U (zonogon P))
    (he' : Set.EqOn (potential P g) V (zonogon P)) :
    dist (Jacobian.pairing φ U V) (∫ x, wedgeTest φ f g x ∂(M P)) ≤
      K * (L / (P.card:ℝ)) * (2*‖f‖*‖g‖) := by
  rw [jac_sum hn he he' φ hs,wedge_sum,Real.dist_eq,← sum_sub_distrib]
  let δ := K * (L / (P.card:ℝ))
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hcard : (0:ℝ) < P.card := by exact_mod_cast (show 0 < P.card by omega)
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ pairs P, δ * (2*‖f‖*‖g‖) / (P.card:ℝ)^2 := by
      apply sum_le_sum
      intro p hp
      have hK := tile_compact hp
      have hpos := sub_pos.mpr (R_strict (mem_pairs.mp hp).1 (mem_pairs.mp hp).2.2)
      rw [← sub_mul,abs_mul,← integral_sub (φ.continuous.continuousOn.integrableOn_compact hK)
        (integrableOn_const hK.measure_lt_top.ne),← Real.norm_eq_abs]
      have hbound : ‖∫ x in tile P p.1 p.2, φ x - φ (base P p.1 p.2)‖ ≤
          δ * volume.real (tile P p.1 p.2) := by
        apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
        intro x hx
        rw [← dist_eq_norm]
        exact (hφ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (mark_dist hL hx) K.coe_nonneg)
      refine (mul_le_mul_of_nonneg_right hbound (abs_nonneg _)).trans ?_
      rw [tile_area hp,quotient,abs_div,abs_of_pos hpos]
      calc
        _ = δ * |wedge f g (R P p.1) (R P p.2)| / (P.card:ℝ)^2 := by field_simp
        _ ≤ _ := by gcongr; exact wedge_bound _ _ _ _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hcard)]
      have hle : ((pairs P).card : ℝ) ≤ (P.card:ℝ)^2 := by
        exact_mod_cast (show (pairs P).card ≤ P.card^2 by
          rw [sq,← card_product]
          exact card_le_card (filter_subset _ _))
      rw [mul_comm _ ((P.card:ℝ)^2)]
      exact mul_le_mul_of_nonneg_right hle (by positivity)


theorem determinant_limit {A : ℕ → Finset Pt} {μ : FiniteMeasure PairMark}
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hL : ∀ n, LineBound (A n) L)
    (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 μ))
    {U V : ℕ → C(Pt,ℝ)} {F G : C(Pt,ℝ)} {C D : ℝ≥0}
    (hU : ∀ n, U n ∈ anchored C) (hV : ∀ n, V n ∈ anchored D)
    (hF : F ∈ anchored C) (hG : G ∈ anchored D)
    (ht : Tendsto U atTop (𝓝 F)) (ht' : Tendsto V atTop (𝓝 G))
    (f g : ℝ →ᵇ ℝ)
    (he : ∀ n, 2 ≤ (A n).card → Set.EqOn (potential (A n) f) (U n) (zonogon (A n)))
    (he' : ∀ n, 2 ≤ (A n).card → Set.EqOn (potential (A n) g) (V n) (zonogon (A n)))
    (φ : Pt →ᵇ ℝ) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (hs : HasCompactSupport (⇑φ)) (hΩ : tsupport (⇑φ) ⊆ Ω) :
    (∫ x, φ x * det2 (partials F x) (partials G x)) =
      ∫ z : PairMark, φ z.1 * wedge f g z.2.1 z.2.2 ∂μ := by
  have ha : Tendsto (fun n => Jacobian.pairing φ (U n) (V n)) atTop
      (𝓝 (Jacobian.pairing φ F G)) :=
    Jacobian.weak hφ hs (fun n => (hU n).1) (fun n => (hV n).1) hF.1 hG.1
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht)
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht')
  have hb := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (wedgeTest φ f g)
  refine tendsto_nhds_unique (ha.congr_dist ?_) hb
  have hδ : Tendsto (fun n => L / ((A n).card:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have herr := (hδ.const_mul (K:ℝ)).mul_const (2*‖f‖*‖g‖)
  rw [mul_zero,zero_mul] at herr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ herr
  filter_upwards [hn.eventually (eventually_ge_atTop 2),compact_inside hs hΩ hn] with n hp hi
  exact wedge_error hp (hL n) φ hi hφ f g (he n hp) (he' n hp)

/-- The tested identity for every pair of tests on one common subsequence.
The limiting spatial functions are produced here from the original sets. -/
theorem tested_determinants {A : ℕ → Finset Pt} {μ : FiniteMeasure PairMark}
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hL : ∀ n, LineBound (A n) L)
    (hμ : Tendsto (fun n => M (A n)) atTop (𝓝 μ))
    {ι : Type} [Countable ι] (f : ι → ℝ →ᵇ ℝ) (K : ι → ℝ≥0)
    (hf : ∀ i, LipschitzOnWith (K i) (f i) (Set.Icc 0 1)) :
    ∃ (ψ : ℕ → ℕ) (F : ι → C(Pt,ℝ)), StrictMono ψ ∧
      (∀ i, LipschitzWith (‖f i‖₊ + 2*K i) (F i)) ∧
      (∀ i, ∀ S : Set Pt, IsCompact S → S ⊆ Ω →
        TendstoUniformlyOn (fun n => potential (A (ψ n)) (f i)) (F i) atTop S) ∧
      (∀ᵐ x ∂(volume : Measure Pt), ∀ i, DifferentiableAt ℝ (F i) x) ∧
      ∀ i j (φ : Pt →ᵇ ℝ) {B : ℝ≥0}, LipschitzWith B φ →
        HasCompactSupport (⇑φ) → tsupport (⇑φ) ⊆ Ω →
        (∫ x, φ x * det2 (partials (F i) x) (partials (F j) x)) =
          ∫ z : PairMark, φ z.1 * wedge (f i) (f j) z.2.1 z.2.2 ∂μ := by
  obtain ⟨ψ,F,U,hψ,hF,hU,he,ht,hl,hd⟩ :=
    prefix_limits A hn (fun i => ⇑(f i)) K (fun i => ‖f i‖₊) hf
      (fun i x _ => norm_coe_le_norm _ _)
  refine ⟨ψ,F,hψ,fun i => (hF i).1,hl,hd,?_⟩
  intro i j φ B hφ hs hΩ
  exact determinant_limit (A := A ∘ ψ) (hn.comp hψ.tendsto_atTop) (fun n => hL (ψ n))
    (hμ.comp hψ.tendsto_atTop) (U := fun n => U (ψ n) i) (V := fun n => U (ψ n) j)
    (fun n => hU (ψ n) i) (fun n => hU (ψ n) j) (hF i) (hF j) (ht i) (ht j)
    (f i) (f j) (fun n => he (ψ n) i) (fun n => he (ψ n) j) φ hφ hs hΩ

end
end BLBC.Sweep
