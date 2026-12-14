import BLBC.Section8.Blocks

/-!
# A finite local deficit estimate

A nonempty band is charged once at a representative chosen before
sampling the center. Whenever any partner lands in the inner square,
the representative and every hidden partner land in the outer square.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


abbrev Ends := UnitCoord × UnitCoord
def ends (z : Details) : Ends := (z.1.1,z.2.1.1)
def flags (z : Details) : Bool := z.2.2.1
def abscissas (i : Index) : Ends := (unitCoord i.1.1,unitCoord i.2.1)

lemma ends_cont : Continuous ends := by unfold ends; fun_prop
lemma flags_cont : Continuous flags := by unfold flags; fun_prop

def allTest (f : C(Ends,ℝ)) : C(Details,ℝ) := ⟨f ∘ ends,f.continuous.comp ends_cont⟩

def hiddenTest (f : C(Ends,ℝ)) : C(Details,ℝ) :=
  ⟨fun z => if flags z then f (ends z) else 0,by
    have h : IsClopen {z | flags z = true} :=
      ⟨(isClosed_discrete {true}).preimage flags_cont,(isOpen_discrete {true}).preimage flags_cont⟩
    convert h.continuous_indicator (f.continuous.comp ends_cont) using 1
    ext z
    simp [Set.indicator]⟩

def paid (f : C(Ends,ℝ)) (B : ℕ) (ε : ℝ) : C(Details,ℝ) :=
  (B:ℝ) • hiddenTest f + ContinuousMap.const _ ε

def sampleOne (S : Finset Pt) := if h : S.Nonempty then h.choose else (0 : Pt)

def charge (P : Finset Pt) (K p R B Δ : ℕ) (i : Pt) (r : ℕ × ℕ) (q : Pt) :=
  (region 0 (R+2*K)).indicator (fun _ => B * ((Δ:ℝ)+1))
    (site P q (i,sampleOne (band P (divisions P K) p i r)))

def owed (P : Finset Pt) (f : C(Ends,ℝ)) (B : ℕ) (ε : ℝ) (i : Index) :=
  (B:ℝ) * (if ¬ Visible P i.1 i.2 then f (abscissas i) else 0) + ε

def oscillates (f : C(Ends,ℝ)) (p : ℕ) (ε : ℝ) :=
  ∀ x y, dist x y < 1 / (p:ℝ) → dist (f x) (f y) < ε

variable {P : Finset Pt} {D : SimpleGraph Pt} {i j k : Pt} {L t Δ B p K : ℕ}
  {ε : ℝ} {f : C(Ends,ℝ)}

lemma abscissas_dist (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ x ∈ P, x ∈ square)
    (hj : j ∈ P) (hk : k ∈ P) (hp : 0 < p) {m : ℕ} (e : tag P m p i j = tag P m p i k) :
    dist (abscissas (i,j)) (abscissas (i,k)) < 1 / (p:ℝ) := by
  have he := (Prod.mk.inj e).2
  rw [X_true hx,X_true hx] at he
  rw [abscissas,abscissas,Prod.dist_eq,max_lt_iff]
  refine ⟨by simp; positivity,?_⟩
  change dist (clip j.1) (clip k.1) < _
  rw [clip_eq (hs _ hj).1,clip_eq (hs _ hk).1,Real.dist_eq]
  exact bin_close hp (hs _ hj).1.1 (hs _ hk).1.1 he

lemma hidden_paid (v : Pt → Pt) (q : Pt) (f : C(Ends,ℝ)) (B : ℕ) (ε : ℝ)
    {l : Index} (hl : l ∈ pairs P) :
    paid f B ε (physical P D v q l).2 = owed P f B ε l := by
  simp [paid,hiddenTest,physical,ends,flags,abscissas,pack,hidden,hl,owed]

lemma band_deficit (hx : InjOn Prod.fst (P : Set Pt)) (hs : ∀ x ∈ P, x ∈ square)
    (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P D)
    (hi : i ∈ P) (hp : 0 < p) (hK : 0 < K) (he : 0 ≤ ε)
    (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ 1) (ho : oscillates f p ε)
    (r : ℕ × ℕ) (R : ℕ) (q : Pt) :
    let S := band P (divisions P K) p i r
    (∑ j ∈ S, (region K R).indicator (fun _ => f (abscissas (i,j))) (site P q (i,j))) ≤
      (∑ j ∈ S, (region 0 (R+2*K)).indicator (fun _ => owed P f B ε (i,j)) (site P q (i,j))) +
        charge P K p R B Δ i r q := by
  intro S
  by_cases h : ∃ j ∈ S, site P q (i,j) ∈ region K R
  · obtain ⟨j,hj,hj'⟩ := h
    have hr (k) (hk : k ∈ S) : site P q (i,k) ∈ region 0 (R+2*K) :=
      enlarge hj' (site_dist hs hK ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm) q)
    have hr' : sampleOne S ∈ S := by
      have hn : S.Nonempty := ⟨_,hj⟩
      rw [sampleOne,dite_eq_left hn]
      exact hn.choose_spec
    rw [charge,Set.indicator_of_mem (hr _ hr'),sum_congr (s₁ := S) rfl
      (fun k hk => Set.indicator_of_mem (hr k hk) (fun _ => owed P f B ε (i,k)))]
    simp only [owed,sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
    apply le_trans (b := ∑ j ∈ S, f (abscissas (i,j)))
    · exact sum_le_sum fun _ _ => Set.indicator_le_self' (fun _ _ => hf _) _
    refine anchor_test hB hb ha hi (band_closed _ _ _ _ _) (by simp [band,partners])
      (fun j => f (abscissas (i,j))) (fun _ => hf _) (fun _ => hf' _) ?_
    intro l hl k hk
    obtain ⟨hl,el⟩ := mem_filter.mp hl
    obtain ⟨hk,ek⟩ := mem_filter.mp hk
    have hosc := ho _ _ (abscissas_dist hx hs (mem_filter.mp hl).1 (mem_filter.mp hk).1 hp
      (el.trans ek.symm))
    rw [Real.dist_eq,abs_lt] at hosc
    linarith
  · rw [Finset.sum_eq_zero (fun j hj => Set.indicator_of_notMem
      (fun h' => h ⟨j,hj,h'⟩) _)]
    apply add_nonneg
    · refine sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => ?_) _
      unfold owed
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by split; exact hf _; exact le_rfl)) he
    · exact Set.indicator_nonneg (fun _ _ => by positivity) _

end
end BLBC.Sweep.Local

