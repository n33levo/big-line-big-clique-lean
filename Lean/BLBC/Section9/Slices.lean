import BLBC.Section9.Endpoints

/-!
# The original finite restrictions have bounded changes and ordinary limits
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

namespace Scene
variable {ξ : Measure ℝ} {ω : Process} {φ : ℕ → ℕ} (s : Scene ξ ω φ)

def slice (s : Scene ξ ω φ) (R : ℕ) (u : Pt) (n : ℕ) := cut (s.P n) (s.q n) R u
def budget (s : Scene ξ ω φ) (R : ℕ) (u v : Pt) :=
  s.L + (R:ℝ) * max ‖u‖ ‖v‖
def windowCount (s : Scene ξ ω φ) (R : ℕ) (u v : Pt) :=
  2 * ∑ h ∈ box (s.budget R u v + s.L), size ω h

lemma slice_bound (R : ℕ) (u : Pt) :
    ∀ᶠ n in along, ‖s.prefixAt n (s.slice R u n)‖ ≤ s.L + (R:ℝ) * ‖u‖ := by
  filter_upwards [s.large,(back_windows s.grow s.pos s.interior R ‖u‖).filter_mono along_le]
    with n hn h
  exact cut_bound (s.inj n) hn (s.unit n) (s.lines n) (h _ (s.center n) _ le_rfl)

lemma slice_bounds (R : ℕ) (u v : Pt) :
    ∀ᶠ n in along, ‖s.prefixAt n (s.slice R u n)‖ ≤ s.budget R u v ∧
      ‖s.prefixAt n (s.slice R v n)‖ ≤ s.budget R u v := by
  filter_upwards [s.slice_bound R u,s.slice_bound R v] with n h₁ h₂
  exact ⟨h₁.trans (by unfold budget; gcongr; exact le_max_left _ _),
    h₂.trans (by unfold budget; gcongr; exact le_max_right _ _)⟩

theorem bounded_changes (R : ℕ) (u v : Pt) :
    ∀ᶠ n in along, (changes (s.P n) (s.slice R u n) (s.slice R v n)).card ≤
      s.windowCount R u v := by
  filter_upwards [s.large,s.slice_bounds R u v,
    (s.regularity (s.budget R u v + s.L)).filter_mono along_le] with n hn h h'
  exact (changes_card (s.inj n) hn (s.unit n) (s.lines n) h.1 h.2).trans
    (Nat.mul_le_mul_left _ h'.1)

theorem change_limit {R : ℕ} {u v : Pt} {k : ℕ → Pt}
    (hk : ∀ᶠ n in along, k n ∈ changes (s.P n) (s.slice R u n) (s.slice R v n)) :
    ∃ x : EndMark, Tendsto (fun n => s.endpoint n (k n)) along (𝓝 x) ∧ near ξ x.1 := by
  have he := (s.large.and ((s.slice_bounds R u v).and hk)).mono fun n h =>
    change_hit (s.inj n) h.1 (s.unit n) (s.lines n) h.2.1.1 h.2.1.2 h.2.2
  obtain ⟨i,hi⟩ := choose_along he
  have hnear : s.Nearby i := by
    refine ⟨s.budget R u v + s.L,?_⟩
    filter_upwards [hi] with n h
    have hh := mem_filter.mp h.1
    exact ⟨hh.1,by simpa only [loc,mem_closedBall,dist_zero_right] using hh.2⟩
  obtain ⟨x,y,hx,hy,h₁,h₂,_⟩ := s.nearby_limits hnear
  rcases Ultrafilter.eventually_or.mp (hi.mono fun _ h => h.2) with h|h
  · exact ⟨x,hx.congr' (h.mono fun n e => congrArg (s.endpoint n) e.symm),h₁⟩
  · exact ⟨y,hy.congr' (h.mono fun n e => congrArg (s.endpoint n) e.symm),h₂⟩

end Scene

end
end BLBC.Sweep.Layers

