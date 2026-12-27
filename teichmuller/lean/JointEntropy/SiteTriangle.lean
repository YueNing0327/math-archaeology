import JointEntropy.SitePhysical
import JointEntropy.SitePair

/-! No assumptions on coefficients remain in the residual three-cycle
problem. One tests the same angular price on the same three-axis grid. -/
open Teichmuller
namespace JointEntropy.Grid.Site

def Triangle (p : ℝ) : Prop :=
  ∀ {m : ℕ}, [NeZero m] → ∀ A : Set (Cell 3 m), ∀ i j k,
    i≠j → j≠k → k≠i → 0 ≤ net p A i j + net p A j k + net p A k i

theorem rows_of_triangle {p : ℝ} (hp : 1<p) (h : Triangle p) : Quart.LocalRows p := by
  intro m hm A
  refine ⟨net p A,⟨?_,?_,h A⟩,?_⟩
  · intro i; simp [net]
  · intro i j hij
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hij.symm
    obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq hij
    have ht' : net p A (i.succAbove l) i = Aprice p A (i.succAbove l) t-Quart.V A :=
      (congrArg (net p A (i.succAbove l)) ht.symm).trans (net_side ..)
    rw [net_side,ht']
    linarith only [pair hp A i l t ht]
  · intro a ha k i
    exact net_row ha hp k A i

end JointEntropy.Grid.Site

namespace Teichmuller
open JointEntropy.Grid
theorem sharp_four_of_triangle (h : Site.Triangle (R 4)) : SharpIn 4 :=
  sharp_four_of_local (Site.rows_of_triangle
    (by linarith only [(rect_bounds (show 3 ≤ 4 by decide)).1]) h)
end Teichmuller
