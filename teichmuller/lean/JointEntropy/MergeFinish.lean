import JointEntropy.MergeRow
import JointEntropy.MergeInvoice
import JointEntropy.MergeCollect

/-! Only the first projection on scalar grid subgraphs remains for the
endpoint: no hypothesis on the unfiltered tables or BV competitors. -/
open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid
variable {d : ℕ} {p r : ℝ}

theorem tangential_of_first [NeZero d] (hr : 9 ≤ r) (hp : p ∈ Icc (5:ℝ) 6.07)
    (h₁ : ∀ m : ℕ, [NeZero m] → FirstProjection d m r p)
    {a : Table (d+2)} (ha : Positive a) :
    TangentialCuts a p 1.377 (midB r) := by
  intro k m hm A i
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr (NeZero.pos m) : 0 < (m:ℝ)) d)
  rw [show k.succAbove i = axis k i from rfl, fullBill_eq]
  exact (fullBill_reduce ha hr hp (h₁ m) k i A).trans (mix_wall ha hp k i A)

theorem wins_of_first (hd : 9 ≤ d)
    (hp : p ∈ Icc (5:ℝ) (Teichmuller.R (d+2)))
    (h₁ : ∀ m : ℕ, [NeZero m] → FirstProjection d m d p) : BoxWins (d+2) p := by
  have : NeZero d := ⟨by omega⟩
  have hr : (9:ℝ) ≤ d := by exact_mod_cast hd
  have hupper := (Teichmuller.mid_range (show 11 ≤ d+2 by omega)).2
  apply wins_of_tangential (d := d+1) (by omega) ⟨by linarith only [hp.1], hp.2⟩
  intro a ha _
  have he : ((d+1+1:ℕ):ℝ)-2 = d := by push_cast; ring
  rw [he]
  exact tangential_of_first hr ⟨hp.1,hp.2.trans hupper.le⟩ h₁ ha

theorem equality_of_first (hd : 9 ≤ d)
    (h₁ : ∀ m : ℕ, [NeZero m] → FirstProjection d m d (Teichmuller.R (d+2))) :
    pStar (d+2) = Teichmuller.R (d+2) := by
  have hn : 3 ≤ d+2 := by omega
  have hp := (Teichmuller.mid_range (show 11 ≤ d+2 by omega)).1
  have hw := wins_of_first hd ⟨hp,le_rfl⟩ h₁
  exact le_antisymm (pStar_bounds hn).2.1
    ((geometric_greatest hn).2 ⟨by linarith only [hp], hw⟩)

end JointEntropy.Grid
