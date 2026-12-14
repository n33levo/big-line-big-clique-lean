import BLBC.Section8.Weighted

/-!
# Passing to the realized limit at fixed scale
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


variable {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {q : ℕ → Pt} {ω : Process} {Q : Set Pt} {L R : ℕ} {δ : ℝ}

lemma blow_convergence (ht : Tendsto (fun n => raw (A n) (D n) (v n) (q n)) atTop (𝓝 ω))
    (hR : 0 < R) (i : Test) (S : Set Pt) (hc : IsCompact S) :
    TendstoUniformlyOn (fun n => blow i (raw (A n) (D n) (v n) (q n)) R)
      (blow i ω R) atTop S := by
  have h := signal_convergence ht i _ (hc.image
    (show Continuous (fun x : Pt => (R:ℝ) • x) by fun_prop))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  have hR' : (0:ℝ) < R := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ (mul_pos hR' he)] with n hn x hx
  simp only [blow,dist_eq_norm,← mul_sub,norm_mul,norm_inv,Real.norm_natCast,inv_mul_lt_iff₀ hR']
  exact (dist_eq_norm _ _).symm.trans_lt (hn _ (Set.mem_image_of_mem _ hx))

lemma jac_convergence (ht : Tendsto (fun n => raw (A n) (D n) (v n) (q n)) atTop (𝓝 ω))
    (hR : 0 < R) (i j : Test) :
    Tendsto (fun n => jac i j R (raw (A n) (D n) (v n) (q n))) atTop (𝓝 (jac i j R ω)) :=
  Jacobian.weak (cone_lip 1) (cone_compact 1)
    (fun _ => blow_lip i _ _) (fun _ => blow_lip j _ _) (blow_lip i ω R) (blow_lip j ω R)
    (blow_convergence ht hR i) (blow_convergence ht hR j)

lemma stat_convergence (ht : Tendsto (fun n => raw (A n) (D n) (v n) (q n)) atTop (𝓝 ω))
    (hw : validLists ω) (hR : 0 < R) (a : ℝ) (f : C(Details,ℝ)) :
    Tendsto (fun n => stat R a f (raw (A n) (D n) (v n) (q n))) atTop (𝓝 (stat R a f ω)) := by
  have hv : finiteLists ω := fun h => ⟨_,mt (hw h _).mp (lt_irrefl _)⟩
  simp_rw [stat_eq]
  exact (vague ht hv ((weight_cont a f).comp (shrink_cont R)) (comp_shrink_compact hR a f)).div_const _

lemma back_windows (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hd : 0 < δ) (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ Second.polygon (A n))
    (R : ℕ) (C : ℝ) : ∀ᶠ n in atTop, ∀ q ∈ Q, ∀ x, ‖x‖ ≤ C →
      back (A n).card R q x ∈ Second.polygon (A n) := by
  filter_upwards [bounded_windows hn hd hin (R*C)] with n h q hq x hx
  apply h q hq
  rw [norm_smul,Real.norm_natCast]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem local_error (hx : ∀ n, InjOn Prod.fst (A n : Set Pt))
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square) (hl : ∀ n, LineBound (A n) L)
    (hn : Tendsto (fun n => (A n).card) atTop atTop) (hd : 0 < δ)
    (hin : ∀ᶠ n in atTop, cthickening δ Q ⊆ Second.polygon (A n))
    (hw : validLists ω) (hr : Realized Q A D v ω) (hR : 0 < R) (hL : L ≤ R)
    (i j : Test) : dist (jac i j R ω) (stat R 1 (wedgeMark i j) ω) ≤
      L / (R:ℝ) * factor i j * stat R 3 1 ω := by
  obtain ⟨l,q,hℓ,hq,ht,_⟩ := hr
  refine le_of_tendsto_of_tendsto ((jac_convergence ht hR i j).dist
    (stat_convergence ht hw hR 1 (wedgeMark i j))) ((stat_convergence ht hw hR 3 1).const_mul _) ?_
  filter_upwards [hℓ.eventually (back_windows hn hd hin R 1),
    (hn.comp hℓ).eventually (eventually_ge_atTop 2)] with n h h₂
  exact jac_error (hx _) (hs _) (hl _) h₂ hR hL (h _ (hq n)) (D _) (v _) i j

end
end BLBC.Sweep.Local

