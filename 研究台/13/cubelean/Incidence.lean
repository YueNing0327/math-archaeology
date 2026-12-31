/-
SPDX-License-Identifier: Apache-2.0
Short failure ledger at the threshold. Only exact one-axis rollbacks are
used. Every label is equally likely to participate in a double hit.
-/
import Attainment
import NoisyBound

open Finset Function
noncomputable section
namespace CubeTest
namespace Replacement
variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [DecidableEq I] [Fintype I]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
  (R : Replacement I X Y)

def failure : ℝ := (joint R.fresh).E (fun x => if (R.common x).card ≠ 1 then 1 else 0)

def doubles : ℝ := (joint R.fresh).E (fun x => if (R.common x).card = 2 then 1 else 0)

def hit (i : I) : ℝ := (joint R.fresh).E
  (fun x => if i ∈ R.common x ∧ (R.common x).card = 2 then 1 else 0)

omit [Fintype I] in
theorem hit_rate (m : R.Matched) (i : I) :
    (joint R.fresh).E (tensor (R.H i)) = R.marginal i := by
  let a := fun j b => (R.fresh j).w b * R.H i j b
  calc
    _ = ∑ x : Point X, ∏ j, a j (x j) := by
      simp only [a, prod_mul_distrib]
      rfl
    _ = ∏ j, ∑ b, a j b := (Fintype.prod_sum a).symm
    _ = _ := prod_congr rfl fun j _ => m i j

omit [DecidableEq J] in
theorem tensor_event (i : I) (x : Point X) :
    tensor (R.H i) x = if i ∈ R.common x then 1 else 0 := by
  simp [tensor, H, bit, prod_boole, common]

variable [Nonempty J] {R}

theorem Tight.cases_card (t : R.Tight) (x : Point X) :
    (R.common x).card = 0 ∨ (R.common x).card = 1 ∨ (R.common x).card = 2 := by
  have h := t.unit x
  unfold err at h
  omega

theorem Tight.risk (t : R.Tight) : R.failure = R.delta := by
  apply congrArg (joint R.fresh).E
  ext x
  rcases t.cases_card x with h|h|h <;> norm_num [realError,err,h]

theorem Tight.balance (t : R.Tight) : R.failure = 2 * R.doubles := by
  have z : (joint R.fresh).E (realError R.err) = 0 := by
    have h := orthogonal (G := fun _ => 1) (j := Classical.arbitrary J)
      (R.centered t.matched t.once) (fun _ _ => rfl)
    simpa [corr] using h
  calc
    _ = R.failure + (joint R.fresh).E (realError R.err) := by rw [z, add_zero]
    _ = _ := by
      unfold failure doubles
      rw [← Law.add, ← Law.smul]
      apply congrArg (joint R.fresh).E
      ext x
      rcases t.cases_card x with h|h|h <;> norm_num [realError,err,h]

theorem Tight.sign_test (t : R.Tight) (i : I) :
    corr R.fresh (realError R.err) (R.sign i) = R.failure := by
  rw [t.risk]
  apply congrArg (joint R.fresh).E
  ext x
  by_cases h : R.err x = 0
  · simp [realError,h]
  rw [t.signed x h]
  rcases t.unit x with q|q|q <;> norm_num [realError,q]

theorem Tight.double_test (t : R.Tight) (i : I) :
    corr R.fresh (realError R.err) (tensor (R.H i)) = R.hit i := by
  apply congrArg (joint R.fresh).E
  ext x
  rw [tensor_event]
  by_cases hi : i ∈ R.common x
  · have q : 0 < (R.common x).card := card_pos.mpr ⟨i,hi⟩
    rcases t.cases_card x with h|h|h
    · exact (q.ne' h).elim
    · norm_num [realError,err,h,hi]
    · norm_num [realError,err,h,hi]
  · simp [hi]

/-- The failure probability equals 2^k times any fixed label's
joint probability of being present in a double hit. -/
theorem Tight.incidence (t : R.Tight) (i : I) :
    R.failure = 2 ^ Fintype.card J * R.hit i := by
  rw [← t.sign_test i, sign, corr_contrast (R.centered t.matched t.once), t.double_test]

theorem Tight.double_positive (t : R.Tight) : 0 < R.doubles := by
  obtain ⟨x,hx⟩ := t.double
  have h : (R.common x).card = 2 := by unfold err at hx; omega
  exact Law.positive _ (fun _ => by split <;> norm_num) ⟨x,by simp [h]⟩

theorem Tight.conditional (t : R.Tight) (i : I) :
    R.hit i / R.doubles = 2 / (Fintype.card I : ℝ) := by
  have n : (Fintype.card I : ℝ) = 2 ^ Fintype.card J := by exact_mod_cast t.size
  rw [n]
  apply (div_eq_div_iff t.double_positive.ne' (by positivity)).mpr
  rw [mul_comm (R.hit i), ← t.incidence, t.balance]

theorem Tight.cap (t : R.Tight) (i : I) :
    R.failure ≤ 2 ^ Fintype.card J * R.marginal i := by
  rw [t.incidence i, ← R.hit_rate t.matched i]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Law.mono
  intro x
  rw [R.tensor_event]
  by_cases h : i ∈ R.common x
  · simp only [h,true_and,ite_true]; split <;> norm_num
  · simp [h]

end Replacement

namespace Raw
variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [DecidableEq I] [Fintype I]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
  (R : Raw I X Y)

theorem failure_eq : R.trim.failure = R.failure := by
  let f := fun x : Point X =>
    if (univ.filter fun i => ∀ j, i ∈ R.S j (x j)).card ≠ 1 then (1 : ℝ) else 0
  exact support_E R.fresh f

theorem cap [Nonempty J] (m : R.Matched) (h : R.Proper)
    (n : Fintype.card I = 2 ^ Fintype.card J) (i : I) :
    R.failure ≤ 2 ^ Fintype.card J * R.marginal i := by
  by_cases b : 0 < R.failure
  · have t : R.trim.Tight :=
      ⟨R.trim_matched.mpr m,(R.trim_proper.mpr h).once,R.trim_fails.mpr b,n⟩
    rw [← R.failure_eq, ← R.trim_marginal]
    exact t.cap i
  · have p : 0 ≤ R.marginal i := by
      unfold marginal
      exact prod_nonneg fun j _ => sum_nonneg fun a _ =>
        mul_nonneg ((R.old j).nonneg a) (bit_bounds _ _).1
    exact (not_lt.mp b).trans (mul_nonneg (by positivity) p)

end Raw
end CubeTest
