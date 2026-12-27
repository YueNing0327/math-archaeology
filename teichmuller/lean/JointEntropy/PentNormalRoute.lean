import JointEntropy.PentNormalExit
import JointEntropy.PentNormalDrain
import JointEntropy.MinAxisFinish

/-! The residual row weights may vanish, so drain against the positive
original submatrix, stopping as soon as one more source is exhausted.
Only this stationary part needs the positional triangle; its last edge
to the first sink is paid by the genuine positional exit inequality. -/
open Set Teichmuller
namespace JointEntropy.Grid.Pent
open Quart
variable {m : ℕ} [NeZero m] {p : ℝ}

theorem price_links (hp : 1 < p) (hr : RectTest 5 p) (hu : p ≤ 9.5) (A : Set (Cell 4 m))
    (k : Fin 4) : Links (fun i j => price p A (k.succAbove i) (k.succAbove j))
      (N p A ∘ k.succAbove) (pi₃ A ∘ k.succAbove) (pi₂ A ∘ k.succAbove) := by
  have steps (i j : Fin 4) (h : i ≠ j) : N p A i ≤ price p A i j + pi₃ A j ∧
      pi₃ A i ≤ price p A i j + pi₂ A j := by
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h.symm
    rw [price_side]
    exact ⟨(step_links hp hr hu A i l).1,(step_links hp hr hu A i l).2.1⟩
  have pairwise (i j : Fin 4) (h : i ≠ j) : 0 ≤ price p A i j + price p A j i := by
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h.symm
    obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq h
    have ht' : price p A (i.succAbove l) i = C p A (i.succAbove l) t-V A :=
      (congrArg (price p A (i.succAbove l)) ht.symm).trans (price_side ..)
    rw [price_side,ht']
    linarith only [Quart.pair hp A i l t ht]
  have ne {i j : Fin 3} (h : i ≠ j) : k.succAbove i ≠ k.succAbove j :=
    fun he => h (Fin.succAbove_right_injective he)
  exact ⟨fun i => by simp [price],fun i j h => pairwise _ _ (ne h),
    fun i j h => (steps _ _ (ne h)).1,fun i j h => (steps _ _ (ne h)).2,
    fun _ => normal_two hp hu A _,fun _ => pi₃_le A _⟩

theorem net_local (hp : 1 < p) (hu : p ≤ 9.5) (A : Set (Cell 4 m)) (k : Fin 4) :
    Local (fun i j => net p A (k.succAbove i) (k.succAbove j)) := by
  have eq (x y : Fin 4) (u : Fin 3) (h : x.succAbove u = y) :
      net p A x y = Site.Aprice p A x u - V A := h ▸ net_side p A x u
  have pairwise (i j : Fin 4) (h : i ≠ j) : 0 ≤ net p A i j + net p A j i := by
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h.symm
    obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq h
    rw [net_side,eq _ _ _ ht]
    linarith only [Site.pair hp A i l t ht]
  have tri (i j r : Fin 4) (h : i ≠ j) (h' : j ≠ r) (h'' : r ≠ i) :
      0 ≤ net p A i j + net p A j r + net p A r i := by
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq h.symm
    obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq h'.symm
    obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq h''.symm
    rw [eq _ _ _ hl,eq _ _ _ hs,eq _ _ _ ht]
    have hr : p ∈ Ioc (1:ℝ) Cross.P := ⟨hp,hu.trans (by norm_num [Cross.P])⟩
    linarith only [MinAxis.cyclic hr A hl hs ht]
  have ne {i j : Fin 3} (h : i ≠ j) : k.succAbove i ≠ k.succAbove j :=
    fun he => h (Fin.succAbove_right_injective he)
  exact ⟨fun i => by simp [net],fun i j h => pairwise _ _ (ne h),
    fun i j r h h' h'' => tri _ _ _ (ne h) (ne h') (ne h'')⟩

theorem remainder (hp : 1 < p) (hr : RectTest 5 p) (hu : p ≤ 9.5) (A : Set (Cell 4 m))
    (Q : Table 4) (X Y W t : Pt 4) (k : Fin 4)
    (hq : ∀ i j, i ≠ j → 0 < Q i j) (hz : ∀ i, Q i i = 0)
    (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i) (ht : ∀ i, 0 ≤ t i) (hk : t k = 0)
    (hb : ∀ i, Y i + (∑ j, t i * Q i j) = X i + ∑ j, t j * Q j i)
    (ha : ∀ i, (∑ j, Q i j * net p A i j) ≤ W i)
    (hc : ∀ i, (∑ j, Q i j * price p A i j) ≤ W i) :
    (∑ i, X i * N p A i) ≤ ∑ i, (Y i * pi₁ A i + t i * W i) := by
  refine drain_bound Q (net p A) (price p A) X Y W t (N p A) (pi₃ A) (pi₂ A) (pi₁ A) k
    hq hz hx hy ht hk hb ha hc (net_local hp hu A k) (price_links hp hr hu A k)
    (fun i => (terminal hp A i).2.2) (terminal hp A k).2.1 ?_ ?_
  · intro i h
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h.symm
    rw [net_side];exact exit_site hp A i l
  · intro i h
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h.symm
    rw [price_side];exact (step_links hp hr hu A i l).2.2

end JointEntropy.Grid.Pent
