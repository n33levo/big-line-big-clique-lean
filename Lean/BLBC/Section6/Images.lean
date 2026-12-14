import BLBC.Section6.Nonrigid
import BLBC.Section6.Product

/-!
# The actual point sets in the square and their empirical laws
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset Set Classical
noncomputable section

def fitted (A : Finset Pt) (l : Param → Pt) (x z y a b : ℝ) :=
  (retain A l (Icc a b)).image ((stage A l x z y).fit A)

lemma empirical_image {Q : Finset Pt} {g : Pt → ℝ × Pt} {f : Pt → Pt} (hne : Q.Nonempty)
    (hi : InjOn f (Q : Set Pt)) (he : ∀ p, (g p).2 = f p) :
    (empirical Q g).map Prod.snd = empirical (Q.image f) id := by
  apply Subtype.ext
  apply Measure.ext
  intro U hU
  change ((empirical Q g : Measure (ℝ × Pt)).map Prod.snd) U =
    (empirical (Q.image f) id : Measure Pt) U
  rw [Measure.map_apply measurable_snd hU,empirical_apply hne (measurable_snd hU),
    empirical_apply (hne.image f) hU,card_image_of_injOn hi]
  have hcard : ((Q.image f).filter fun p => id p ∈ U).card =
      (Q.filter fun p => g p ∈ Prod.snd ⁻¹' U).card := by
    rw [filter_image,card_image_of_injOn (hi.mono (show (↑(Q.filter fun p => id (f p) ∈ U) :
      Set Pt) ⊆ Q from fun _ h => (mem_filter.mp h).1))]
    congr 1
    ext p
    simp only [mem_filter,Set.mem_preimage,he,id]
  exact congrArg ENNReal.ofReal (congrArg (fun n : ℕ => (n:ℝ) / Q.card) hcard.symm)

lemma Stage.Valid.fst_inj {s : Stage} (hs : s.Valid) {A Q : Finset Pt}
    (hQ : Q ⊆ A) (h : ∀ p ∈ Q, X A p ∈ Icc s.a s.c) :
    InjOn Prod.fst (↑(Q.image (s.fit A)) : Set Pt) := by
  intro i hi j hj he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  have he' := hs.horiz_strict.injOn (h _ hp) (h _ hq) he
  exact congrArg _ (X_inj (hQ hp) (hQ hq) he')

variable {A : ℕ → Finset Pt} {l : CutFamily} {P : Measure Pt} {x z y a b : ℝ}

theorem fitted_facts {L t Δ B : ℕ} (hB : ThmBound L t Δ B) (hB' : 0 < B)
    {D : ℕ → SimpleGraph Pt} {w : ℕ → Pt → Pt}
    (had : ∀ n, Admissible L t Δ (A n) (D n))
    (hw : ∀ n, IsMotion (A n) (w n) ∧ ¬ IsProjectiveOn (A n) (w n))
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hc : ColumnRanks P x z y) (hr : Respects A l P x z y) (ha : x < a) (hb : b < y)
    (hs : Tendsto (fun n => (retain (A n) (l n) (Icc a b)).card) atTop atTop) :
    ∀ᶠ n in atTop, let Q := fitted (A n) (l n) x z y a b
      Q.card = (retain (A n) (l n) (Icc a b)).card ∧ (∀ p ∈ Q, p ∈ square) ∧
      InjOn Prod.fst (Q : Set Pt) ∧
      (markedLaw (A n) (l n) x z y a b).map Prod.snd = empirical Q id ∧
      ∃ (D' : SimpleGraph Pt) (w' : Pt → Pt), Admissible L t Δ Q D' ∧
        IsMotion Q w' ∧ ¬ IsProjectiveOn Q w' := by
  filter_upwards [(actual_ordinal hn hc hr).1,strip_margin hn hc ha hb,fit_square hn hc hr ha hb,
    hs.eventually (eventually_ge_atTop (B * (Δ + L + 1))),hs.eventually (eventually_gt_atTop 0)]
    with n hv hm hfit hsize hne
  have hQ := convex_retain (A n) (l n) a b
  obtain ⟨ha',hw'⟩ := restriction hB hB' (had n) (hw n) hQ hsize
  have hstrip : ∀ p ∈ retain (A n) (l n) (Icc a b),
      X (A n) p ∈ Icc (abscissa (A n) x) (abscissa (A n) y) :=
    fun p hp => hm p (hQ.1 hp) (mem_band.mp hp).2.1
  have hchart := hv.chart hQ.1 hstrip (inv_pos.mpr (stage (A n) (l n) x z y).cap_pos)
  refine ⟨card_image_of_injOn hchart.inj,?_,hv.fst_inj hQ.1 hstrip,
    empirical_image (card_pos.mp hne) hchart.inj (fun _ => rfl),hchart.nonrigid ha' hw'⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact hfit _ hq

end
end BLBC.Sweep
