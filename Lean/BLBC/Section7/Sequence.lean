import BLBC.Section7.Quantile
import BLBC.Section6.Images

/-!
# A fixed quantile for the whole sequence

Use η = 1/(200 B (L+1)). The order statistic has index
n − ⌊η n⌋ = ⌈(1−η)n⌉, using just natural-number arithmetic.
-/
namespace BLBC.Sweep
open MeasureTheory Finset Filter Topology Set Classical
noncomputable section

def divisor (B L : ℕ) := 200 * B * (L+1)
def cutoff (B L n : ℕ) := n - n / divisor B L
def largeVel (P : Finset Pt) (w : Pt → Pt) := P.filter fun p => 1 < ‖w p‖

variable {B L Δ t n : ℕ} {P : Finset Pt} {w : Pt → Pt}

lemma divisor_pos (hb : 0 < B) (L : ℕ) : 0 < divisor B L := by unfold divisor; positivity


end
end BLBC.Sweep
