import BLBC.Section5.Rectangles
import BLBC.Section5.Atoms

/-!
# A measure bound from the Plücker relation

The argument is on sets. In particular it does not need a choice of
pointwise representatives of the Radon–Nikodym derivatives of D.
-/
namespace BLBC.Sweep
open MeasureTheory Filter
open scoped NNReal ENNReal
noncomputable section

lemma real_smul {X : Type} [MeasurableSpace X] (c : ℝ≥0) (P : Measure X) (S : Set X) :
    (c • P).real S = c * P.real S := by
  change ((c:ℝ≥0∞) * P S).toReal = _
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal]
  rfl

lemma real_le_of_le {X : Type} [MeasurableSpace X] {P Q : Measure X} [IsFiniteMeasure Q]
    (h : P ≤ Q) (S : Set X) : P.real S ≤ Q.real S :=
  ENNReal.toReal_mono (measure_ne_top _ _) (h S)

lemma real_mono_ae {X : Type} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P]
    {A B : Set X} (h : A ≤ᵐ[P] B) : P.real A ≤ P.real B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

lemma real_zero_ae {X : Type} [MeasurableSpace X] {P : Measure X} {A : Set X}
    (h : ∀ᵐ x ∂P, x ∉ A) : P.real A = 0 := by
  rw [measureReal_def,compl_mem_ae_iff.mp h,ENNReal.toReal_zero]

def Planar (P : Measure Pt) : Prop :=
  ∃ v : Set ℝ → Pt, ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
    P.real (A ×ˢ B) - P.real (B ×ˢ A) = det2 (v A) (v B)

lemma Rectangles.planar {P : Measure Pt} (h : Rectangles P) : Planar P := ⟨onSet P,h⟩

def Before (A B : Set ℝ) := ∀ x ∈ A, ∀ y ∈ B, x < y

variable {P : Measure Pt} {A E W X Y : Set ℝ}

lemma plucker_rect (hp : Planar P) (ho : ∀ᵐ p ∂P, p.1 < p.2)
    (ha : MeasurableSet A) (hw : MeasurableSet W) (hx : MeasurableSet X) (hy : MeasurableSet Y)
    (haw : Before A W) (hax : Before A X) (hay : Before A Y) (hxw : Before X W) (hyw : Before Y W) :
    P.real (A ×ˢ W) * P.real (X ×ˢ Y) + P.real (A ×ˢ X) * P.real (Y ×ˢ W) =
    P.real (A ×ˢ W) * P.real (Y ×ˢ X) + P.real (X ×ˢ W) * P.real (A ×ˢ Y) := by
  obtain ⟨v,hv⟩ := hp
  have he {S T : Set ℝ} (hs : MeasurableSet S) (ht : MeasurableSet T) (hb : Before S T) :
      P.real (S ×ˢ T) = det2 (v S) (v T) := by
    have hz : P.real (T ×ˢ S) = 0 :=
      real_zero_ae (ho.mono fun p h h' => h.not_gt (hb _ h'.2 _ h'.1))
    rw [← hv S T hs ht,hz,sub_zero]
  have id := det2_plucker (v A) (v X) (v Y) (v W)
  rw [he ha hw haw,he ha hx hax,he ha hy hay,he hx hw hxw,he hy hw hyw]
  rw [← hv X Y hx hy] at id
  linarith only [id]

variable [IsFiniteMeasure P]

lemma snd_cut (P : Measure Pt) (A E : Set ℝ) (hX : MeasurableSet X) :
    (P.restrict (A ×ˢ E)).snd.real X = P.real (A ×ˢ (X ∩ E)) := by
  rw [measureReal_def,Measure.snd_apply hX,Measure.restrict_apply (measurable_snd hX)]
  congr 2
  ext p
  exact and_left_comm

lemma fst_cut (P : Measure Pt) (E W : Set ℝ) (hX : MeasurableSet X) :
    (P.restrict (E ×ˢ W)).fst.real X = P.real ((X ∩ E) ×ˢ W) := by
  rw [measureReal_def,Measure.fst_apply hX,Measure.restrict_apply (measurable_fst hX)]
  congr 2
  ext p
  exact and_assoc.symm

theorem plucker_measures (hp : Planar P) (ho : ∀ᵐ p ∂P, p.1 < p.2)
    (ha : MeasurableSet A) (he : MeasurableSet E) (hw : MeasurableSet W)
    (haw : Before A W) (hae : Before A E) (hew : Before E W) :
    let c := (P (A ×ˢ W)).toNNReal
    let M := P.restrict (E ×ˢ E)
    let α := (P.restrict (A ×ˢ E)).snd
    let β := (P.restrict (E ×ˢ W)).fst
    c • M + α.prod β = c • M.map Prod.swap + β.prod α := by
  dsimp only
  apply Measure.ext_prod
  intro X Y hx hy
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  simp only [← measureReal_def]
  rw [measureReal_add_apply,measureReal_add_apply,real_smul,real_smul,measureReal_prod_prod,
    measureReal_prod_prod,map_measureReal_apply measurable_swap (hx.prod hy),
    show Prod.swap ⁻¹' (X ×ˢ Y) = Y ×ˢ X by ext p; exact and_comm,
    measureReal_restrict_apply (hx.prod hy),measureReal_restrict_apply (hy.prod hx),
    Set.prod_inter_prod,Set.prod_inter_prod,snd_cut _ _ _ hx,snd_cut _ _ _ hy,
    fst_cut _ _ _ hx,fst_cut _ _ _ hy]
  exact plucker_rect hp ho ha hw (hx.inter he) (hy.inter he) haw
    (fun _ h _ h' => hae _ h _ h'.2) (fun _ h _ h' => hae _ h _ h'.2)
    (fun _ h _ h' => hew _ h.2 _ h') (fun _ h _ h' => hew _ h.2 _ h')

/-- Restricting the signed identity to the upper half of the square
and dropping the nonnegative term gives the required upper bound. -/
theorem plucker_upper (hp : Planar P) (ho : ∀ᵐ p ∂P, p.1 < p.2)
    (ha : MeasurableSet A) (he : MeasurableSet E) (hw : MeasurableSet W)
    (haw : Before A W) (hae : Before A E) (hew : Before E W) :
    P.real (A ×ˢ W) * P.real (E ×ˢ E) ≤ P.real (E ×ˢ W) * P.real (A ×ˢ E) := by
  let c := (P (A ×ˢ W)).toNNReal
  let M := P.restrict (E ×ˢ E)
  let α := (P.restrict (A ×ˢ E)).snd
  let β := (P.restrict (E ×ˢ W)).fst
  let U := {p : Pt | p.1 < p.2}
  have hu : MeasurableSet U := measurableSet_lt measurable_fst measurable_snd
  have hm : ∀ᵐ p ∂M, p.1 < p.2 := ae_restrict_of_ae ho
  have h₁ : M.real U = P.real (E ×ˢ E) := by
    rw [← measureReal_restrict_apply_univ (μ := P) (E ×ˢ E)]
    apply measureReal_congr
    filter_upwards [hm] with p h
    simp [U,h]
  have h₂ : (M.map Prod.swap).real U = 0 := by
    rw [map_measureReal_apply measurable_swap hu]
    exact real_zero_ae (hm.mono fun _ h => h.not_gt)
  have h₃ : (β.prod α).real U ≤ P.real (E ×ˢ W) * P.real (A ×ˢ E) := by
    apply (measureReal_mono (Set.subset_univ U)).trans
    rw [← Set.univ_prod_univ,measureReal_prod_prod]
    unfold α β
    rw [fst_cut _ _ _ MeasurableSet.univ,snd_cut _ _ _ MeasurableSet.univ,
      Set.univ_inter]
  have hid : c • M + α.prod β = c • M.map Prod.swap + β.prod α :=
    plucker_measures hp ho ha he hw haw hae hew
  have h := congrArg (fun μ : Measure Pt => μ.real U) hid
  rw [measureReal_add_apply,measureReal_add_apply,real_smul,real_smul,h₁,h₂,mul_zero,zero_add] at h
  exact (le_add_of_nonneg_right measureReal_nonneg).trans (h.le.trans h₃)

end
end BLBC.Sweep
