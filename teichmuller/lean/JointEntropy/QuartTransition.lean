import JointEntropy.QuartTransitionCharge
import JointEntropy.QuartDue
import JointEntropy.QuartStack
import JointEntropy.QuartPrice
import JointEntropy.QuartFirst

/-! rank-chain (13), (15), (16) on one plane. The packed columns occur
only inside an estimate; the outgoing prices use the actual columns.
The same width fee is cancelled separately in each transition. -/
open Set Teichmuller
open scoped Classical
namespace JointEntropy.Grid.Quart
variable {m : ℕ} [NeZero m] {p : ℝ}

/-- The two price transfers use a common expression. The empty-space
correction is c times the difference between deck width and area. -/
theorem due_pay (hp : 1 < p) (I : Rows m) (f : ℝ → ℝ) (c : ℝ)
    (hf : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun x => x*f x))
    (hc : ∀ v ∈ Icc (0:ℝ) (frac (deck I)),
      frac (deck I)*kernel p (v/frac (deck I)) + v*(f (frac (deck I))+c) ≤
        v*f v+c*frac (deck I)) :
    let L := frac (deck I)
    let V := (∑ y, frac (I y))/(m:ℝ)
    due p I + V*(f L+c) ≤ (∑ x, pay f (col I x))/(m:ℝ) + c*L := by
  intro L V
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hi (x : Fin m) :
      L*kernel p (frac (packed I x)/L) + frac (packed I x)*(f L+c) ≤
      pay f (packed I x)+c*L := hc _ ⟨(frac_mem _).1,stack_le I x⟩
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => hi x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, stack_mass,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hu := div_le_div_of_nonneg_right
    (h.trans (add_le_add (stack I f hf) le_rfl)) hm.le
  rw [add_div, add_div, mul_div_cancel_left₀ _ hm.ne', mul_div_right_comm] at hu
  rw [due_eq hp I]
  exact hu

/-- D₂(v) is evaluated at the original row length v. There is one
constant L per nonempty row, giving precisely L² after averaging. -/
theorem step_pay (I : Rows m) :
    let L := frac (deck I)
    let V := (∑ y, frac (I y))/(m:ℝ)
    (∑ y, pay D₂ (I y))/(m:ℝ) ≤ L^2 + V*(D₁ L-1) := by
  intro L V
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hi (y : Fin m) : pay D₂ (I y) ≤
      (deck I).indicator (fun _ => L) y + frac (I y)*(D₁ L-1) := by
    by_cases hy : y ∈ deck I
    · have hL : 0 < L := div_pos
        (Nat.cast_pos.mpr ((ncard_pos (deck I).toFinite).mpr ⟨y,hy⟩)) hm
      rw [indicator_of_mem hy]
      exact step ⟨hy,(frac_mem _).2⟩ ⟨hL,(frac_mem _).2⟩
    · have hz : frac (I y) = 0 := le_antisymm (not_lt.mp hy) (frac_mem _).1
      simp [pay, hz, hy]
  have hdeck : (∑ y, (deck I).indicator (fun _ => L) y) = ((deck I).ncard:ℝ)*L := by
    simpa [ncard_eq_toFinset_card'] using
      Finset.sum_indicator_subset (fun _ => L) (Finset.subset_univ (deck I).toFinset)
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => hi y)) hm.le).trans_eq ?_
  rw [Finset.sum_add_distrib, hdeck, ← Finset.sum_mul, add_div, mul_div_right_comm,
    mul_div_right_comm _ (D₁ L-1), sq]
  rfl

theorem transition (hp : 1 < p) (hr : RectTest 4 p) (I : Rows m) :
    let V := (∑ y, frac (I y))/(m:ℝ)
    ((∑ y, premium p (I y))/(m:ℝ) ≤ cost p I - V + (∑ x, pay D₂ (col I x))/(m:ℝ)) ∧
    ((∑ y, pay D₂ (I y))/(m:ℝ) ≤ cost p I - V + (∑ x, pay D₁ (col I x))/(m:ℝ)) := by
  dsimp only [cost]
  constructor
  · have hc := due_pay hp I D₂ (tol (frac (deck I))) concave_two
      (fun _ hv => cancel_two hp hr (frac_mem _) hv)
    have h := first_pay hp hr I
    dsimp only at h hc
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, add_div, mul_div_right_comm] at h
    linarith only [hc,h]
  · have hc := due_pay hp I D₁ 0 concave_one (fun _ hv => cancel_one hp (frac_mem _) hv)
    have h := step_pay I
    dsimp only at h hc
    linarith only [hc,h,sq_nonneg (frac (poor I))]

end JointEntropy.Grid.Quart
