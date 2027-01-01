/-
SPDX-License-Identifier: Apache-2.0
Sharpness by a blank symbol and one revealing label per cell. Construction
is uniform in the starting data, including eps = 0 and eps = 1.
-/
import Certificate

open Finset
noncomputable section
namespace Peel
namespace Model
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]
  (B : Model I X)

def prior : Option (Cells X) → ℝ
  | none => B.eps
  | some c => (1-B.eps) * B.rho c

variable [∀ j, DecidableEq (X j)]
def report : Option (Cells X) → ∀ j, X j → ℝ
  | none => B.axis
  | some c => fun j a => if c j = a then 1 else 0

omit [∀ j, DecidableEq (X j)] in
theorem output_total : ∑ i, B.prior i = 1 := by
  rw [Fintype.sum_option]
  simp only [prior,← mul_sum,B.rho_total]
  ring

theorem output_axis (j : J) (a : X j) :
    (∑ i, B.prior i * B.report i j a) = B.axis j a := by
  have e := B.rho_axes j (fun b => if b = a then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at e
  rw [Fintype.sum_option]
  simp only [prior,report,mul_assoc,← mul_sum]
  simp only [mul_ite,mul_one,mul_zero]
  rw [e]
  ring

def blank : Model (Option (Cells X)) X where
  p := B.prior
  hp i := by
    cases i with
    | none => exact B.eps_range.1
    | some c => exact mul_nonneg (sub_nonneg.mpr B.eps_range.2) (B.rho_nonneg c)
  total := B.output_total
  P := B.report
  hP i j a := by
    cases i with
    | none => exact (B.live _ _).le
    | some c => simp [report]; split <;> norm_num
  norm i j := by
    cases i with
    | none => exact B.axis_total j
    | some c => simp [report]
  live j a := by rw [B.output_axis]; exact B.live _ _

theorem blank_axis : B.blank.axis = B.axis := by
  ext j a
  exact B.output_axis j a

theorem blank_nu : B.blank.nu = B.nu := by
  ext c
  rw [nu,B.blank_axis,nu]

theorem blank_none (c : Cells X) : B.blank.Q none c = B.eps * B.nu c := rfl

theorem blank_some (x c : Cells X) :
    B.blank.Q (some x) c = if x = c then (1-B.eps) * B.rho c else 0 := by
  rw [Q]
  simp only [blank,prior,report,prod_boole,mem_univ,forall_const,← funext_iff]
  split <;> simp_all

theorem blank_u : B.blank.u = B.u := by
  ext c
  rw [u,column,Fintype.sum_option,B.blank_none]
  simp only [B.blank_some,sum_ite_eq',mem_univ,ite_true]
  exact (B.mix c).symm

theorem blank_peel : B.blank.peeled none = B.eps := by
  rw [peeled,B.blank_none,B.blank_nu,mul_div_cancel_right₀ _ (B.nu_pos _).ne']

omit [∀ j, DecidableEq (X j)] in
/-- A revealing cell has zero peel unless there is only one cell. In the
latter case, the original eps was already 1 and every revealing weight is zero. -/
theorem singleton_full [Subsingleton (Cells X)] : B.eps = 1 := by
  have h (c : Cells X) : B.nu c = 1 := by
    have e := B.nu_total
    rw [sum_eq_single c] at e
    · exact e
    · exact fun b _ ne => (ne (Subsingleton.elim _ _)).elim
    · simp
  have g (i : I) (c : Cells X) : B.Q i c = B.p i := by
    have e := B.feasible.row i
    rw [sum_eq_single c] at e
    · exact e
    · exact fun b _ ne => (ne (Subsingleton.elim _ _)).elim
    · simp
  simp only [eps,peeled,h,g,div_one,B.total]

theorem reveal_peel (x : Cells X) : B.blank.peeled (some x) = 0 := by
  rcases subsingleton_or_nontrivial (Cells X) with h|h
  · apply B.blank.min_zero _ x
    rw [B.blank_some,B.singleton_full]
    simp
  · obtain ⟨c,hc⟩ := exists_ne x
    apply B.blank.min_zero _ c
    rw [B.blank_some,ite_eq_right hc.symm]

theorem blank_eps : B.blank.eps = B.eps := by
  rw [eps,Fintype.sum_option]
  simp only [B.blank_peel,B.reveal_peel,sum_const_zero,add_zero]

theorem blank_rho : B.blank.rho = B.rho := by
  ext c
  rw [rho,B.blank_eps,B.blank_nu,B.blank_u,rho]

theorem blank_flat : B.blank.FlatOnChange := by
  intro i p c _
  cases i with
  | none => rw [B.blank_none,B.blank_peel,B.blank_nu]
  | some x => rw [B.reveal_peel] at p; exact False.elim (lt_irrefl _ p)

theorem blank_additive : B.blank.AdditiveResidual := by
  intro i z
  cases i with
  | none =>
    rw [B.blank_peel] at z
    refine ⟨0,fun _ _ => 0,?_⟩
    intro c ne
    simp [B.blank_none,z] at ne
  | some x =>
    refine ⟨Real.log (B.blank.rho x) - Real.log (B.blank.nu x),fun _ _ => 0,?_⟩
    intro c ne
    by_cases a : x = c
    · simp [a]
    · simp [B.blank_some,a] at ne

/-- This is an equality for the true maximum of the synthetic subtables,
not merely the conditional entropy of some feasible completion. -/
theorem sharp :
    B.blank.u = B.u ∧ B.blank.eps = B.eps ∧ B.blank.nu = B.nu ∧
      B.blank.M - B.blank.eta = (1-B.eps)*divg B.rho B.nu := by
  refine ⟨B.blank_u,B.blank_eps,B.blank_nu,?_⟩
  rw [B.blank.equality_of_tests B.blank_flat B.blank_additive,
      B.blank_eps,B.blank_rho,B.blank_nu]

end Model
end Peel
