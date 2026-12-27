import JointEntropy.QuartPair
import JointEntropy.QuartLift
import JointEntropy.QuartTransition
import JointEntropy.QuartBalance
import JointEntropy.HexFinish

/-! The distributional row bound for every through-normal edge
and every pair is now unconditional at the actual endpoint. -/
open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid.Quart
variable {m : ℕ} [NeZero m] {p : ℝ}

theorem step_links (hp : 1<p) (hr : RectTest 4 p) (A : Set (Cell 3 m))
    (i : Fin 3) (j : Fin 2) :
    N p A i ≤ C p A i j - V A + pi₂ A (i.succAbove j) ∧
    pi₂ A i ≤ C p A i j - V A + pi₁ A (i.succAbove j) := by
  obtain ⟨hc,hv,hn,hi,hj⟩ := lift hp A i j D₂
  have he := (lift hp A i j D₁).2.2.2.2
  rw [hc,hv,hn,pi₂,pi₁,hi,hj,he]
  simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact ⟨Finset.sum_le_sum (fun x _ => (transition hp hr (matrix A i j x)).1),
    Finset.sum_le_sum (fun x _ => (transition hp hr (matrix A i j x)).2)⟩

theorem links (hp : 1<p) (hr : RectTest 4 p) (A : Set (Cell 3 m)) :
    Links (price p A) (N p A) (pi₂ A) (pi₁ A) := by
  refine ⟨?_,?_,?_,?_,fun i => (terminal hp A i).2.1,fun i => (terminal hp A i).2.2⟩
  · intro i; simp [price]
  · intro i j h
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h.symm
    obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq h
    have ht' : price p A (i.succAbove l) i = C p A (i.succAbove l) t-V A :=
      (congrArg (price p A (i.succAbove l)) ht.symm).trans (price_side ..)
    rw [price_side,ht']
    linarith only [pair hp A i l t ht]
  · intro i j h
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h.symm
    rw [price_side]
    exact (step_links hp hr A i l).1
  · intro i j h
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h.symm
    rw [price_side]
    exact (step_links hp hr A i l).2

/-- What remains of the local method: another simultaneous row estimate,
used only on the stationary part. No proposition about shape optimality
or estimates for cycles through the fixed face enters this definition. -/
def LocalRows (p : ℝ) : Prop :=
  ∀ {m : ℕ}, [NeZero m] → ∀ A : Set (Cell 3 m), ∃ B : Table 3,
    Local B ∧ ∀ {a : Table 4}, Positive a → ∀ k i, ∑ j, Q a p k i j * B i j ≤ residual a p k A i

end JointEntropy.Grid.Quart

namespace Teichmuller
open JointEntropy.Grid

theorem sharp_four_of_local (h : Quart.LocalRows (R 4)) : SharpIn 4 := by
  have hp : 1 < R 4 := by linarith only [(rect_bounds (show 3 ≤ 4 by decide)).1]
  apply (sharp_iff_endpoint (by decide)).mpr
  apply boxWins_of_cuts (d := 3) hp
  intro a ha hb k m hm A
  obtain ⟨B,hB,hw⟩ := h A
  exact Quart.settle ha hp hb k A hB (hw ha k)
    (Quart.links hp (rect_greatest (by decide : 3 ≤ 4)).1 A)

end Teichmuller
