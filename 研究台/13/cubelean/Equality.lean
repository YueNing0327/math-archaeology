/-
SPDX-License-Identifier: Apache-2.0
The only labels charged by the bound are those that vary on every new axis.
At the threshold every label must saturate the pointwise signed inequality.
-/
import Replacement

open Finset Function
noncomputable section
namespace CubeTest
namespace Replacement
variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [DecidableEq I] [Fintype I]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
  (R : Replacement I X Y)

def Active (i : I) : Prop := ∀ j, ∃ a b, R.H i j a ≠ R.H i j b

open Classical in
def activeLabels : Finset I := univ.filter R.Active

/-- Refined (3), ignoring every label that is constant on any one axis. -/
theorem active_bound [Nonempty J] (m : R.Matched) (h : R.Once) (bad : R.Fails) :
    2 ^ Fintype.card J ≤ R.activeLabels.card := by
  classical
  let j₀ := Classical.arbitrary J
  let x := (joint R.fresh).available.some
  let v := fun (i : I) (j : J) => ∃ a b, R.H i j a ≠ R.H i j b
  let lo := fun i j => if v i j then 0 else R.H i j (x j)
  let hi := fun i j => if v i j then 1 else R.H i j (x j)
  have b : ∀ i j a, lo i j ≤ R.H i j a ∧ R.H i j a ≤ hi i j := by
    intro i j a
    by_cases t : v i j
    · simp only [lo, hi, ite_eq_left t]
      exact bit_bounds i _
    · have g : R.H i j a = R.H i j (x j) := by
        by_contra ha
        exact t ⟨a, x j, ha⟩
      simp [lo, hi, t, g]
  have u := interval_duality R.fresh R.err (R.nonzero bad) (R.centered m h)
    (fun (_ : Unit) _ => -1) (fun _ => ⟨j₀, fun _ _ => rfl⟩)
    (fun _ => 1) R.H R.decomposition lo hi b
  have d (i : I) : (∏ j, (hi i j - lo i j)) = if R.Active i then 1 else 0 := by
    have t (j : J) : hi i j - lo i j = if v i j then 1 else 0 := by
      by_cases w : v i j <;> simp [lo, hi, w]
    simp only [t, prod_boole, mem_univ, forall_const]
    exact if_congr (show (∀ j, v i j) ↔ R.Active i from Iff.rfl) rfl rfl
  have t : (2 : ℝ) ^ Fintype.card J ≤ R.activeLabels.card := by
    simpa [d, sum_boole, activeLabels] using u.1.trans u.2
  exact_mod_cast t

def sign (i : I) : Point X → ℝ := tensor (contrast (fun _ => 1) (R.H i))

omit [DecidableEq J] in
theorem sign_le (i : I) (x : Point X) :
    realError R.err x * R.sign i x ≤ |realError R.err x| := by
  have s : |R.sign i x| ≤ 1 := by
    rw [show (1 : ℝ) = ∏ _j : J, (1 : ℝ) by simp]
    apply tensor_bound
    intro j a
    unfold contrast H
    obtain ⟨l,u⟩ := bit_bounds i (R.S j a)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) s)

theorem saturation [Nonempty J] (m : R.Matched) (h : R.Once)
    (n : Fintype.card I = 2 ^ Fintype.card J) :
    (∀ x, R.err x = 0 ∨ R.err x = 1 ∨ R.err x = -1) ∧
    ∀ x, R.err x ≠ 0 → ∀ i, R.sign i x = realError R.err x := by
  let W := R.fresh
  let f := realError R.err
  let P := joint W
  let j := Classical.arbitrary J
  have rn : (Fintype.card I : ℝ) = 2 ^ Fintype.card J := by exact_mod_cast n
  have z := contrast_identity (R.centered m h)
    (fun (_ : Unit) _ => -1) (fun _ => ⟨j, fun _ _ => rfl⟩)
    (fun _ => 1) R.H R.decomposition (fun _ _ => 1)
  have e : 2 ^ Fintype.card J * P.E (fun x => f x ^ 2) =
      ∑ i, corr W f (R.sign i) := by simp only [one_mul] at z; exact z
  have a : ∀ i ∈ univ, corr W f (R.sign i) ≤ P.E (fun x => |f x|) :=
    fun i _ => P.mono (R.sign_le i)
  have b : (∑ i, corr W f (R.sign i)) = ∑ _ : I, P.E (fun x => |f x|) := by
    refine (sum_le_sum a).antisymm ?_
    rw [← e, sum_const, nsmul_eq_mul, card_univ, rn]
    exact mul_le_mul_of_nonneg_left (P.mono fun x => integer_square (R.err x)) (by positivity)
  have t : P.E (fun x => f x ^ 2) ≤ P.E (fun x => |f x|) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 ^ Fintype.card J by positivity)
    rw [e, b, sum_const, nsmul_eq_mul, card_univ, rn]
  have d (x : Point X) : |f x| = f x ^ 2 :=
    P.rigidity (fun y => integer_square (R.err y)) t x
  refine ⟨fun x => unit_error (R.err x) (d x).ge, ?_⟩
  intro x hn i
  have g := (sum_eq_sum_iff_of_le a).mp b i (mem_univ _)
  have c : f x * R.sign i x = |f x| := P.rigidity (R.sign_le i) g.ge x
  apply mul_left_cancel₀ (show f x ≠ 0 from Int.cast_ne_zero.mpr hn)
  rw [c, d, sq]

end Replacement
end CubeTest
