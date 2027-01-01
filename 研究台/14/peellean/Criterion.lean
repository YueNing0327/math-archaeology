/-
SPDX-License-Identifier: Apache-2.0
Constructive test for additive restrictions on a support rectangle. Anchor
at x, then compare an arbitrary cell y with its individual axis moves. The
signed combination cancels every side table. This yields the necessity in
PairOracle §7 without assuming any multiplier or full-support theorem.
-/
import Variations

open Function
open Finset
noncomputable section
namespace Peel
namespace Model
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]
  {B : Model I X} {R : Table I X}

section Probe
variable [DecidableEq (Cells X)]

def atom (x z : Cells X) : ℝ := if z = x then 1 else 0

def probe (x y z : Cells X) : ℝ :=
  atom y z - atom x z - ∑ j, (atom (update x j (y j)) z - atom x z)

theorem atom_sum (x : Cells X) (g : Cells X → ℝ) : ∑ z, atom x z * g z = g x := by
  simp [atom]

theorem probe_sum (x y : Cells X) (g : Cells X → ℝ) :
    ∑ z, probe x y z * g z =
    g y - g x - ∑ j, (g (update x j (y j)) - g x) := by
  simp only [probe,sub_mul,sum_mul,sum_sub_distrib,atom_sum]
  rw [sum_comm,sum_comm (f := fun z (_ : J) => atom x z * g z)]
  simp only [atom_sum]

theorem probe_total (x y : Cells X) : ∑ z, probe x y z = 0 := by
  simpa using probe_sum x y (fun _ => 1)

theorem probe_fixed (x y : Cells X) (j : J) (g : X j → ℝ) :
    ∑ z, probe x y z * g (z j) = 0 := by
  rw [probe_sum x y (fun z => g (z j))]
  rw [sum_eq_single j]
  · simp
  · intro l _ ne
    rw [update_of_ne ne.symm, sub_self]
  · simp

theorem probe_supported (i : I) {x y : Cells X} (a : B.Q i x ≠ 0) (b : B.Q i y ≠ 0)
    (z : Cells X) (p : probe x y z ≠ 0) : B.Q i z ≠ 0 := by
  have hx := B.feasible.support a
  have hy := B.feasible.support b
  have swapped (j : J) : B.Q i (update x j (y j)) ≠ 0 := by
    apply mul_ne_zero hx.1
    apply prod_ne_zero_iff.mpr
    intro k _
    by_cases e : k = j
    · subst k; rw [update_self]; exact hy.2 j
    · rw [update_of_ne e]; exact hx.2 k
  intro h
  have zx : z ≠ x := fun e => a (e ▸ h)
  have zy : z ≠ y := fun e => b (e ▸ h)
  have zu (j : J) : z ≠ update x j (y j) := fun e => swapped j (e ▸ h)
  exact p (by simp [probe,atom,zx,zy,zu])

end Probe

/-- On any full supported row of an optimal table the log
posterior is additive there. This also applies away from the peeled case. -/
theorem Fits.local_posterior (h : B.Fits R) (optimal : conditional R = B.M)
    (i : I) (live : ∀ c, B.Q i c ≠ 0 → 0 < R i c) :
    B.Local i (fun c => Real.log (R i c) - Real.log (column R c)) := by
  classical
  let f := fun c => Real.log (column R c) - Real.log (R i c)
  by_cases ex : ∃ x, B.Q i x ≠ 0
  · obtain ⟨x,hx⟩ := ex
    refine ⟨-f x, fun j a => f x - f (update x j a), ?_⟩
    intro y hy
    have d := h.stationary optimal i (probe x y)
      (fun z e => live z (probe_supported i hx hy z e)) (probe_total x y) (probe_fixed x y)
    change ∑ z, probe x y z * f z = 0 at d
    rw [probe_sum] at d
    simp only [sum_sub_distrib] at d ⊢
    have e : Real.log (R i y) - Real.log (column R y) = -f y := by dsimp [f]; ring
    linarith only [e,d]
  · exact ⟨0,fun _ _ => 0,fun c e => (ex ⟨c,e⟩).elim⟩

theorem additivity_forced (B : Model I X) (optimal : conditional B.star = B.M) :
    B.AdditiveResidual := by
  intro i z
  have h (c : Cells X) : B.star i c = B.Q i c := by simp [star,keep,z]
  have g := B.star_fits.local_posterior optimal i (fun c q => by
    rw [h]; exact lt_of_le_of_ne (B.feasible.nn i c) q.symm)
  rw [B.star_column] at g
  obtain ⟨a,u,e⟩ := (B.local_reference i).sub g
  refine ⟨a,u,fun c q => ?_⟩
  have t := e c q
  simp only [h] at t
  dsimp only
  linarith only [t]

/-- PairOracle §7: the full pointwise-and-additive characterization. -/
theorem criterion (B : Model I X) :
    B.M - B.eta = (1-B.eps)*divg B.rho B.nu ↔ B.FlatOnChange ∧ B.AdditiveResidual := by
  constructor
  · intro h
    obtain ⟨g,t⟩ := B.equality_forces h
    exact ⟨g,B.additivity_forced t⟩
  · exact fun h => B.equality_of_tests h.1 h.2

end Model
end Peel
