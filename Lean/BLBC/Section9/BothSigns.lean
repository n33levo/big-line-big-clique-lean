import BLBC.Section9.SlotSigns

/-!
# A common normal vanishes on all supported ordinary endpoints in the interval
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
variable {ν : Measure Details} [IsFiniteMeasure ν]

lemma sign_cont (ξ : Measure ℝ) (ω : Process) (b : Bool) :
    Continuous (fun p : Pt3 × EndMark => orient b (signAt ξ ω p.1 p.2)) := by
  unfold orient signAt transverseAt valueAt transverse
  split <;> fun_prop

lemma negative_zone {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {d : Y} {a : X} {g : Y → EndMark} {F : X × EndMark → ℝ}
    (hf : ContinuousAt g d) (hc : Continuous F) (hx : (g d).1 ∈ Ioo l r)
    (hneg : F (a,g d) < 0) :
    ∃ U V, IsOpen U ∧ a ∈ U ∧ IsOpen V ∧ d ∈ V ∧
      U ×ˢ V ⊆ {x : X × Y | (g x.2).1 ∈ Ioo l r ∧ F (x.1,g x.2) < 0} := by
  have h₁ : Tendsto (fun x : X × Y => g x.2) (𝓝 (a,d)) (𝓝 (g d)) :=
    hf.tendsto.comp (continuous_snd.tendsto (a,d))
  have h₂ : Tendsto (fun x : X × Y => F (x.1,g x.2)) (𝓝 (a,d)) (𝓝 (F (a,g d))) :=
    (hc.tendsto _).comp ((continuous_fst.tendsto (a,d)).prodMk_nhds h₁)
  exact mem_nhds_prod_iff'.mp ((h₁.fst_nhds.eventually (isOpen_Ioo.mem_nhds hx)).and
    (h₂.eventually_lt_const hneg))

lemma support_sign {b e : Bool} {d : Details} {E : Set Pt} {z : ℕ → Pt3} {a : Pt3}
    (ha : OnPlane ω φ ν) (ho : IsOpen E) (hne : E.Nonempty)
    (hz : ∀ᶠ k in along, Separates s l r k (z k)) (ht : Tendsto z along (𝓝 a))
    (he : ∀ᶠ k in atTop, Correct s l r b E k)
    (hd : d ∈ ν.support) (hf : ordinary (takeMark e d))
    (hx : (unpack (takeMark e d)).1 ∈ Ioo l r) :
    0 ≤ orient b (signAt ξ ω a (unpack (takeMark e d))) := by
  by_contra! hneg
  obtain ⟨U,V,hU,hu,hV,hv,hsub⟩ := negative_zone
    (g := fun d => unpack (takeMark e d)) (d := d) (a := a)
    ((unpack_cont hf).tendsto.comp ((takeMark_cont e).tendsto d))
    (sign_cont ξ ω b) hx hneg
  obtain ⟨k,hk,hc,hm,g,t,hgt,heg,hvg⟩ :=
    (hz.and ((he.filter_mono along_le).and ((ht.eventually (hU.mem_nhds hu)).and
      ((sample_hit ha ho hne hV hv hd).filter_mono along_le)))).exists
  have hh := hsub (show (z k,(atSlot ω g t).2) ∈ U ×ˢ V from ⟨hm,hvg⟩)
  exact (not_lt_of_ge (sign_on_slot ho hk hc hgt heg e hh.1)) hh.2

def Vanishes (ξ : Measure ℝ) (ω : Process) (ν : Measure Details) (l r : ℝ) (a : Pt3) :=
  ∀ d ∈ ν.support, ∀ e, ordinary (takeMark e d) → (unpack (takeMark e d)).1 ∈ Ioo l r →
    signAt ξ ω a (unpack (takeMark e d)) = 0

include s in
theorem both_signs [IsProbabilityMeasure ξ] [NullSingletonClass ξ] (ha : OnPlane ω φ ν)
    (hr : rich ξ l r) : ∃ a ∈ normals, Vanishes ξ ω ν l r a := by
  obtain ⟨z,hz⟩ := choose_along ((s.scale_separator hr).filter_mono along_le)
  obtain ⟨a,ha',ht⟩ := compact_along normals_compact (hz.mono fun _ h => h.1)
  refine ⟨a,ha',fun d hd e hf hx => ?_⟩
  have h (b : Bool) : 0 ≤ orient b (signAt ξ ω a (unpack (takeMark e d))) := by
    obtain ⟨E,hE,he,hreg⟩ := s.regions hr b
    exact support_sign (s := s) (e := e) (b := b) ha hE he (hz.mono fun _ h => h.2) ht hreg hd hf hx
  exact le_antisymm (neg_nonneg.mp (h false)) (h true)

end
end BLBC.Sweep.Layers

