/-
SPDX-License-Identifier: Apache-2.0
A sharp minimax statement. Fix only the two summaries u and eps; both
the number of positive labels and the prior are free. The minimum is attained.
-/
import Direct
import LiveLabels

open Finset
noncomputable section
namespace Peel
namespace Model
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]
  (B : Model I X)

/-- Knowledge of u already fixes each axis law. -/
theorem axis_from_u (j : J) (a : X j) [DecidableEq (X j)] :
    B.axis j a = ∑ c, if c j = a then B.u c else 0 := by
  simpa [u,mul_ite] using (B.feasible.columns j (fun b => if b = a then 1 else 0)).symm

theorem same_nu {A : Type} [Fintype A] (T : Model A X) (h : T.u = B.u) : T.nu = B.nu := by
  classical
  ext c
  unfold nu
  exact prod_congr rfl fun j _ => by rw [T.axis_from_u j, B.axis_from_u j,h]

theorem same_residual {A : Type} [Fintype A] (T : Model A X)
    (h : T.u = B.u) (e : T.eps = B.eps) : T.rho = B.rho := by
  ext c
  rw [rho,e,B.same_nu T h,h,rho]

def gaps : Set ℝ :=
  {z | ∃ (A : Type) (_ : Fintype A) (T : Model A X),
    (∀ i, 0 < T.p i) ∧ T.u = B.u ∧ T.eps = B.eps ∧ T.M - T.eta = z}

/-- PairOracle §6: the strongest lower guarantee knowing only (u, eps).
In particular, neither the common marginal laws nor the number or prior
of answers have been added to the defining constraints of gaps. -/
theorem minimax : IsLeast B.gaps ((1-B.eps) * divg B.rho B.nu) := by
  constructor
  · obtain ⟨A,f,T,p,_,h,e,_,q⟩ := B.sharp_positive
    exact ⟨A,f,T,p,h,e,q⟩
  · rintro z ⟨A,f,T,_,h,e,rfl⟩
    have q := T.peeling.2
    rw [B.same_residual T h e,B.same_nu T h,e] at q
    exact q

/-- The four successive prices, with the explicit feasible witness left in. -/
theorem sandwich :
    divg B.u B.nu ≤ (1-B.eps)*divg B.rho B.nu ∧
    (1-B.eps)*divg B.rho B.nu ≤ conditional B.star - B.eta ∧
    conditional B.star - B.eta ≤ B.M - B.eta ∧
    IsLeast B.gaps ((1-B.eps)*divg B.rho B.nu) :=
  ⟨B.original_lower,B.lower_at_star,sub_le_sub (B.le_M B.star_fits) le_rfl,B.minimax⟩

end Model
end Peel
