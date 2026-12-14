import BLBC.Section9.Labels

/-!
# An affine height change retaining a noncollinear projection
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

variable {ξ : Measure ℝ} {ω : Process} {φ : ℕ → ℕ} {s : Scene ξ ω φ}
  {l r : ℝ} {R : ℕ} {u v : Pt}

def offsetY (a p : Pt) := p.2 - lineHeight a p.1
def rescaleY (a : Pt) (d : ℝ) (p : Pt) := offsetY a p / d

lemma on_line {S : Set Pt} (a : Pt) (h : ∀ p ∈ S, offsetY a p = 0) :
    Collinear ℝ S := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨(0,a.2),(1,a.1),fun p hp => ⟨p.1,?_⟩⟩
  have he := h p hp
  unfold offsetY lineHeight at he
  ext <;> simp [vadd_eq_add]
  linarith

lemma rescale_mix (p q a : Pt) (d t : ℝ) :
    rescaleY a d ((1-t) • p + t • q) = (1-t)*rescaleY a d p + t*rescaleY a d q := by
  simp only [rescaleY,offsetY,Prod.snd_add,Prod.smul_snd,smul_eq_mul,
    mix_height a p q (sub_add_cancel 1 t)]
  ring

namespace Layer
variable (w : Layer s l r R u v)

def axisLine (i j : Fin w.M) (n : ℕ) := (joinLine (w.e i n) (w.e j n)).swap

lemma maximal_offset (hm : s.L < w.M) (i j : Fin w.M) :
    ∃ k : Fin w.M, ∀ᶠ n in along,
      0 < |offsetY (w.axisLine i j n) (w.e k n)| ∧
      ∀ t, |offsetY (w.axisLine i j n) (w.e t n)| ≤ |offsetY (w.axisLine i j n) (w.e k n)| := by
  apply Ultrafilter.eventually_exists_iff.mp
  filter_upwards [w.labels,w.card] with n h hcard
  let a := w.axisLine i j n
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun t => |offsetY a (w.e t n)|)
    ⟨i,Finset.mem_univ i⟩
  refine ⟨k,?_,fun t => hk t (Finset.mem_univ t)⟩
  by_contra! hn
  have hle : (s.layerSet l r R u v n).card ≤ s.L := by
    apply s.lines n _ (filter_subset _ _)
    apply on_line a
    intro p hp
    obtain ⟨t,rfl⟩ := h.2.2 p hp
    exact abs_nonpos_iff.mp ((hk t (Finset.mem_univ t)).trans hn)
  omega

structure Height (w : Layer s l r R u v) where
  line : ℕ → Pt
  den : ℕ → ℝ
  val : Fin w.M → ℝ
  pos : ∀ᶠ n in along, 0 < den n
  lim : ∀ i, Tendsto (fun n => rescaleY (line n) (den n) (w.e i n)) along (𝓝 (val i))
  span : ¬ Collinear ℝ (Set.range (fun i => ((w.x i,val i) : Pt)))

theorem height_exists (hm : s.L < w.M) {i j : Fin w.M} (hij : w.x i < w.x j) :
    Nonempty (Height w) := by
  obtain ⟨k,hk⟩ := w.maximal_offset hm i j
  let a := w.axisLine i j
  let d := fun n => |offsetY (a n) (w.e k n)|
  let f := fun t n => rescaleY (a n) (d n) (w.e t n)
  have hpos : ∀ᶠ n in along, 0 < d n := hk.mono fun _ h => h.1
  have he (t) : ∃ y, Tendsto (f t) along (𝓝 y) := by
    have hb : ∀ᶠ n in along, f t n ∈ Icc (-1:ℝ) 1 := by
      filter_upwards [hk,hpos] with n h hd
      apply abs_le.mp
      unfold f rescaleY
      rw [abs_div,abs_of_pos hd]
      exact (div_le_one hd).mpr (h.2 t)
    obtain ⟨y,_,hy⟩ := compact_along isCompact_Icc hb
    exact ⟨y,hy⟩
  choose H hH using he
  have hz : ∀ᶠ n in along, f i n = 0 ∧ f j n = 0 := by
    filter_upwards [(w.xlim i).eventually_lt (w.xlim j) hij] with n hn
    obtain ⟨h₁,h₂⟩ := at_join hn
    simp [f,rescaleY,offsetY,a,axisLine,h₁,h₂]
  have h₁ : H i = 0 := tendsto_nhds_unique_of_eventuallyEq (hH i) tendsto_const_nhds
    (hz.mono fun _ h => h.1)
  have h₂ : H j = 0 := tendsto_nhds_unique_of_eventuallyEq (hH j) tendsto_const_nhds
    (hz.mono fun _ h => h.2)
  have h₃ : |H k| = 1 := by
    apply tendsto_nhds_unique_of_eventuallyEq (hH k).abs tendsto_const_nhds
    filter_upwards [hpos] with n hn
    change |offsetY (a n) (w.e k n) / d n| = 1
    rw [abs_div,abs_of_pos hn]
    exact div_self hn.ne'
  refine ⟨⟨a,d,H,hpos,hH,?_⟩⟩
  intro hcol
  have hc := collinear_det hcol (Set.mem_range_self i) (Set.mem_range_self j) (Set.mem_range_self k)
  simp only [det2,Prod.fst_sub,Prod.snd_sub,h₁,h₂,sub_zero,zero_mul] at hc
  have he' := (mul_eq_zero.mp hc).resolve_left (sub_pos.mpr hij).ne'
  simp [he'] at h₃

end Layer

end
end BLBC.Sweep.Layers

