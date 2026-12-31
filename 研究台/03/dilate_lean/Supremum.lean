/-
SPDX-License-Identifier: Apache-2.0
Extra finitely many moment orders above 2 do not change ANY upper bound
on the absolute success-rate gap, in the integral power-of-two row model.
-/
import Binary

noncomputable section
namespace MomentLift

/-- Positive mass, integer entries, a power of two rows, equal Shannon
information and the requested old moment orders. Dimension is free. -/
def attainable (orders : Set ℕ) : Set ℝ :=
  {z | ∃ (t : ℕ) (R : Rows) (n : ℕ), R.length = 2^n ∧ Integral R ∧
     0 < value (mass t) R ∧ value (gap xlog t) R = 0 ∧
     (∀ j ∈ orders, value (gap (power j) t) R = 0) ∧ |rate t R| = z}

theorem upper_bounds_eq (old : Set ℕ) (K : List ℕ) (hk : ∀ k ∈ K, 3 ≤ k) :
    upperBounds (attainable (old ∪ {j | j ∈ K})) = upperBounds (attainable old) := by
  ext u
  constructor
  · intro hu z hz
    obtain ⟨t,R,_,_,hi,hm,hx,hp,rfl⟩ := hz
    by_contra! bad
    obtain ⟨S,n,c,i,m,x,p,e⟩ := binary_transfer t hi hm hx K hk (sub_pos.mpr bad)
    have mem : |rate t S| ∈ attainable (old ∪ {j | j ∈ K}) := by
      refine ⟨t,S,n,c,i,m,x,?_,rfl⟩
      intro j hj
      rcases hj with hv|hv
      · exact p j (.inr (hp j hv))
      · exact p j (.inl hv)
    have b := hu mem
    have l := abs_sub_le (rate t R) (rate t S) 0
    rw [sub_zero,sub_zero,abs_sub_comm (rate t R) (rate t S)] at l
    linarith only [b,l,e]
  · intro hu z hz
    obtain ⟨t,R,n,c,i,m,x,p,e⟩ := hz
    exact hu (show z ∈ attainable old from
      ⟨t,R,n,c,i,m,x,fun j hj => p j (.inl hj),e⟩)

/-- In particular use old = {2} to preserve an existing quadratic constraint. -/
theorem supremum_iff (old : Set ℕ) (K : List ℕ) (hk : ∀ k ∈ K, 3 ≤ k) (s : ℝ) :
    IsLUB (attainable (old ∪ {j | j ∈ K})) s ↔ IsLUB (attainable old) s := by
  unfold IsLUB
  rw [upper_bounds_eq old K hk]

end MomentLift
