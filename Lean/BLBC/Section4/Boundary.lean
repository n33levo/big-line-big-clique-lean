import BLBC.Section4.Area

/-!
# Exact vertical sections and the limiting open region
-/
namespace BLBC.Sweep
open Classical Finset MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal
noncomputable section

def lower (n : ℕ) (u : ℝ) :=
  roundUp n u * (u - (⌊u*n⌋₊ : ℝ) / n / 2)

def upper (n : ℕ) (u : ℝ) := ((n:ℝ)+1) / n / 2 - lower n (1-u)

def fill (k : ℕ) (a : ℝ) (s : ℕ) : ℝ :=
  (if s < k then 1 else 0) + (if s = k then a else 0)

variable {P : Finset Pt} {u v : ℝ} {c d : Pt → ℝ}

lemma sum_rank (P : Finset Pt) (f : ℕ → ℝ) :
    (∑ i ∈ P, f (rank P (axis P) i)) = ∑ s ∈ range P.card, f s := by
  rw [← image_rank (s := axis P),sum_image]
  exact fun _ hi _ hj h => rank_injOn hi hj h

lemma sum_fill {n k : ℕ} (hk : k < n) (a : ℝ) (f : ℕ → ℝ) :
    (∑ s ∈ range n, fill k a s * f s) = (∑ s ∈ range k, f s) + a*f k := by
  have h : (range n).filter (fun s => s < k) = range k := by
    ext s
    simp only [mem_filter,mem_range]
    omega
  simp only [fill,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib]
  rw [← sum_filter,h,sum_ite_eq',ite_eq_left (mem_range.mpr hk)]

lemma sum_index (n : ℕ) : (∑ k ∈ range n, ((k:ℝ)+1)) = n * ((n:ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

lemma sum_R (P : Finset Pt) (hn : 0 < P.card) :
    (∑ i ∈ P, R P i) = ((P.card:ℝ)+1) / 2 := by
  have hp : (P.card:ℝ) ≠ 0 := by positivity
  unfold R
  rw [← sum_div,sum_rank _ (fun k => (k:ℝ)+1),sum_index]
  field_simp

lemma lower_point (hn : 0 < P.card) (hu : 0 ≤ u) (hu' : u < 1) :
    ∃ c, Box P c ∧ massPoint P c = (u, lower P.card u) ∧
      ∀ d, Box P d → MovesRight P c d := by
  let k := ⌊u * P.card⌋₊
  let a := u * P.card - k
  have hp : 0 < (P.card:ℝ) := by positivity
  have hk : k < P.card := (Nat.floor_lt (mul_nonneg hu hp.le)).mpr (by nlinarith)
  have ha : 0 ≤ a := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have ha' : a < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  let c := fun i => fill k a (rank P (axis P) i)
  refine ⟨c,?_,?_,?_⟩
  · intro i _
    unfold c fill
    split_ifs <;> simp <;> first | omega | exact ⟨ha,ha'.le⟩
  · have h₁ := sum_fill hk a (fun _ => 1)
    simp only [mul_one,sum_const,card_range,nsmul_eq_mul] at h₁
    have h₂ := sum_fill hk a (fun s => (s:ℝ)+1)
    rw [sum_index] at h₂
    unfold massPoint c R
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [sum_rank P (fill k a),h₁]
      unfold a
      field_simp
      ring
    · dsimp only
      simp_rw [← mul_div_assoc]
      rw [← sum_div,sum_rank P (fun s => fill k a s * (s+1:ℝ)),h₂]
      unfold lower roundUp a k
      field_simp
      ring
  · intro d hd i hi j hj h₁ h₂
    have hle : rank P (axis P) i ≤ k := by
      by_contra! h
      have hz : c i = 0 := by simp [c,fill,h.not_gt,h.ne']
      exact h₁.not_ge (hz.le.trans (hd i hi).1)
    have hge : k ≤ rank P (axis P) j := by
      by_contra! h
      have hz : c j = 1 := by simp [c,fill,h,h.ne]
      exact h₂.not_ge ((hd j hj).2.trans hz.ge)
    rcases lt_trichotomy (X P i) (X P j) with e|e|e
    · exact e
    · cases X_inj hi hj e
      exact (h₁.not_ge h₂.le).elim
    · have hlt := rank_lt_of_lt (s := axis P) (q := i) hj
        (Prod.Lex.toLex_lt_toLex.mpr (.inl e))
      omega

lemma complement (hn : 0 < P.card) (hc : Box P c) (he : massPoint P c = (u,v)) :
    Box P (fun k => 1-c k) ∧
    massPoint P (fun k => 1-c k) = (1-u, ((P.card:ℝ)+1) / P.card / 2 - v) := by
  have hp : (P.card:ℝ) ≠ 0 := by positivity
  refine ⟨fun k hk => ⟨sub_nonneg.mpr (hc k hk).2,sub_le_self _ (hc k hk).1⟩,?_⟩
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  ext <;> simp only [massPoint,sub_mul,one_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
    sum_R P hn,sub_div,div_self hp]
  · exact congrArg (1 - ·) h₁
  · rw [h₂]; ring

lemma lower_bound (hn : 0 < P.card) (hu : 0 ≤ u) (hu' : u < 1)
    (hc : Box P c) (he : massPoint P c = (u,v)) : lower P.card u ≤ v := by
  obtain ⟨d,_,hd,hm⟩ := lower_point hn hu hu'
  have hp : (P.card:ℝ) ≠ 0 := by positivity
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj hd
  rw [← h₄,← h₂]
  exact div_le_div_of_nonneg_right
    ((hm c hc).le ((div_left_inj₀ hp).mp (h₃.trans h₁.symm))) (Nat.cast_nonneg _)

lemma zonogon_convex (P : Finset Pt) : Convex ℝ (zonogon P) := by
  rintro _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩ a b ha hb hab
  refine ⟨fun i => a*c i + b*d i,fun i hi => ?_,?_⟩
  · exact ⟨add_nonneg (mul_nonneg ha (hc _ hi).1) (mul_nonneg hb (hd _ hi).1),
      (add_le_add (mul_le_of_le_one_right ha (hc _ hi).2)
        (mul_le_of_le_one_right hb (hd _ hi).2)).trans hab.le⟩
  ext <;> simp only [massPoint,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum] <;> ring

theorem vertical (hn : 0 < P.card) (hu : 0 < u) (hu' : u < 1) :
    (u,v) ∈ zonogon P ↔ lower P.card u ≤ v ∧ v ≤ upper P.card u := by
  have h₁ : 0 ≤ 1-u := sub_nonneg.mpr hu'.le
  have h₂ : 1-u < 1 := sub_lt_self _ hu
  constructor
  · rintro ⟨c,hc,he⟩
    obtain ⟨hd,hd'⟩ := complement hn hc he
    refine ⟨lower_bound hn hu.le hu' hc he,?_⟩
    unfold upper
    linarith [lower_bound hn h₁ h₂ hd hd']
  · rintro ⟨hl,hr⟩
    obtain ⟨c,hc,he,_⟩ := lower_point hn hu.le hu'
    obtain ⟨d,hd,hd',_⟩ := lower_point hn h₁ h₂
    obtain ⟨hf,hf'⟩ := complement hn hd hd'
    rw [sub_sub_cancel] at hf'
    rcases hl.eq_or_lt with h|h
    · exact ⟨c,hc,by rw [he,h]⟩
    have hp := sub_pos.mpr (h.trans_le hr)
    let t := (v - lower P.card u) / (upper P.card u - lower P.card u)
    have ht : 0 ≤ t := (div_pos (sub_pos.mpr h) hp).le
    have ht' : t ≤ 1 := (div_le_one hp).mpr (sub_le_sub_right hr _)
    have hmix : (1-t) • (u,lower P.card u) + t • (u,upper P.card u) = (u,v) := by
      have heq : t * (upper P.card u - lower P.card u) = v - lower P.card u :=
        div_mul_cancel₀ _ hp.ne'
      ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      · ring
      · linarith
    exact hmix ▸ zonogon_convex P ⟨_,hc,he⟩ ⟨_,hf,hf'⟩
      (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)


def Ω : Set Pt := {p | 0 < p.1 ∧ p.1 < 1 ∧ p.1^2/2 < p.2 ∧ p.2 < p.1 - p.1^2/2}

lemma omega_open : IsOpen Ω := by
  unfold Ω
  simp only [Set.ofPred_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop

lemma omega_square : Ω ⊆ square := by
  rintro ⟨x,y⟩ ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨⟨h₁.le,h₂.le⟩,le_trans (by positivity) h₃.le,
    h₄.le.trans ((sub_le_self _ (by positivity)).trans h₂.le)⟩

lemma lower_lim (hu : 0 ≤ u) : Tendsto (fun n => lower n u) atTop (𝓝 (u^2/2)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (a := u) hu).comp tendsto_natCast_atTop_atTop
  convert (roundUp_limit hu).mul (tendsto_const_nhds (x := u) |>.sub (h.div_const 2)) using 2
  · rfl
  · ring

lemma upper_lim (hu : u ≤ 1) : Tendsto (fun n => upper n u) atTop (𝓝 (u-u^2/2)) := by
  have h : Tendsto (fun n : ℕ => ((n:ℝ)+1)/n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [add_div,div_self (by positivity : (n:ℝ) ≠ 0)]
  convert (h.div_const 2).sub (lower_lim (sub_nonneg.mpr hu)) using 2
  · rfl
  · ring

lemma graph_null (f : ℝ → ℝ) (hf : Continuous f) : ∀ᵐ x : Pt ∂volume, x.2 ≠ f x.1 := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd
    (hf.measurable.comp measurable_fst)).compl).mpr
  filter_upwards with x
  rw [ae_iff]
  simp only [not_ne_iff,Function.comp_apply]
  exact measure_singleton (f x)

lemma eventually_zonogon {A : ℕ → Finset Pt}
    (hn : Tendsto (fun n => (A n).card) atTop atTop) :
    ∀ᵐ x ∂(volume : Measure Pt).restrict square,
      ∀ᶠ n in atTop, x ∈ zonogon (A n) ↔ x ∈ Ω := by
  have hi : ∀ᵐ x ∂(volume : Measure Pt).restrict square, x ∈ innerSquare := by
    rw [ae_iff,Measure.restrict_apply' square_compact.measurableSet,Set.inter_comm]
    exact square_boundary
  filter_upwards [hi,ae_restrict_of_ae (graph_null (fun u => u^2/2) (by fun_prop)),
    ae_restrict_of_ae (graph_null (fun u => u-u^2/2) (by fun_prop))] with x hx hlo hhi
  have h₁ := hx.1.1
  have h₂ := hx.1.2
  have hl := (lower_lim h₁.le).comp hn
  have hu := (upper_lim h₂.le).comp hn
  have hleft : ∀ᶠ n in atTop, lower (A n).card x.1 ≤ x.2 ↔ x.1^2/2 < x.2 := by
    rcases lt_or_gt_of_ne hlo with h|h
    · filter_upwards [hl.eventually_const_lt h] with n h'
      exact iff_of_false h'.not_ge h.not_gt
    · filter_upwards [hl.eventually_lt_const h] with n h'
      exact iff_of_true h'.le h
  have hright : ∀ᶠ n in atTop, x.2 ≤ upper (A n).card x.1 ↔ x.2 < x.1-x.1^2/2 := by
    rcases lt_or_gt_of_ne hhi with h|h
    · filter_upwards [hu.eventually_const_lt h] with n h'
      exact iff_of_true h'.le h
    · filter_upwards [hu.eventually_lt_const h] with n h'
      exact iff_of_false h'.not_ge h.not_gt
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hleft,hright] with n hp h₃ h₄
  exact (vertical (v := x.2) hp h₁ h₂).trans (by simp only [Ω,Set.mem_ofPred_eq,h₁,h₂,h₃,h₄,true_and])

theorem integral_zonogon {A : ℕ → Finset Pt}
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (f : Pt →ᵇ ℝ) :
    Tendsto (fun n => ∫ x in zonogon (A n), f x) atTop (𝓝 (∫ x in Ω, f x)) := by
  let μ := (volume : Measure Pt).restrict square
  have hrest (S : Set Pt) (hs : S ⊆ square) (hm : MeasurableSet S) :
      (∫ x, S.indicator (⇑f) x ∂μ) = ∫ x in S, f x := by
    rw [integral_indicator hm,show μ.restrict S = volume.restrict S from
      Measure.restrict_restrict_of_subset hs]
  rw [← hrest Ω omega_square omega_open.measurableSet]
  have ht : Tendsto (fun n => ∫ x, (zonogon (A n)).indicator (⇑f) x ∂μ) atTop
      (𝓝 (∫ x, Ω.indicator (⇑f) x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    · filter_upwards [hn.eventually (eventually_ge_atTop 2)] with n hp
      exact (f.continuous.measurable.indicator (zonogon_measurable hp)).aestronglyMeasurable
    · filter_upwards with n
      filter_upwards with x
      rw [Set.indicator]
      split
      · exact norm_coe_le_norm _ _
      · simp
    · exact integrableOn_const square_compact.measure_lt_top.ne
    · filter_upwards [eventually_zonogon hn] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with n hn'
      simp only [Set.indicator,hn']
  apply ht.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 2)] with n hp
  exact hrest _ (zonogon_subset _) (zonogon_measurable hp)

end
end BLBC.Sweep
