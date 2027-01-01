/-
SPDX-License-Identifier: Apache-2.0
Two different losses above the sharp summary-only guarantee: the known
scalar log-sum slack and a certified gain from a supported single-row move.
Both are computed from the supplied subtables, without optimizing a coupling.
-/
import PeelTheorem
import SafeStep

open Finset
noncomputable section
namespace Peel
namespace Model
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]
  (B : Model I X)

def slack : ℝ := ∑ i, ∑ c, (B.peeled i * term (B.rho c) (B.nu c) -
  term (B.star i c) (B.Q i c))

theorem slack_nonneg : 0 ≤ B.slack :=
  sum_nonneg fun i _ => sum_nonneg fun c _ => sub_nonneg.mpr (B.row_kl i c)

theorem slack_identity :
    conditional B.star - B.eta = (1-B.eps) * divg B.rho B.nu + B.slack := by
  rw [ledger B.star_fits,B.star_column]
  unfold slack
  simp only [sum_sub_distrib,← mul_sum,← sum_mul,divg,eps]
  ring

theorem slack_zero : B.slack = 0 ↔ B.FlatOnChange := by
  rw [← B.star_exact,B.slack_identity,add_eq_left]

theorem unpeeled {i : I} (z : B.peeled i = 0) : B.star i = B.Q i := by
  funext c
  simp [star,keep,z]

/-- A computable, strictly positive lower bound on the price of a failed
additivity test in any unpeeled layer. D and the denominator are defined
only from the data; no information about an optimizer enters. -/
theorem improvement (i : I) (z : B.peeled i = 0) (d : Cells X → ℝ)
    (zero : ∑ c, d c = 0)
    (fixed : ∀ j (g : X j → ℝ), ∑ c, d c * g (c j) = 0)
    (live : ∀ c, d c ≠ 0 → B.Q i c ≠ 0)
    (diff : slope (B.Q i) B.rho d ≠ 0) :
    0 < award (B.Q i) B.rho d ∧
    (1-B.eps) * divg B.rho B.nu + B.slack + award (B.Q i) B.rho d ≤ B.M - B.eta := by
  have active (c : Cells X) (h : d c ≠ 0) : 0 < B.star i c := by
    rw [B.unpeeled z]
    exact lt_of_le_of_ne (B.feasible.nn _ _) (live c h).symm
  have t := B.star_fits.award_bound i d zero fixed active (by
    rw [B.unpeeled z,B.star_column]; exact diff)
  rw [B.unpeeled z,B.star_column] at t
  exact ⟨t.1,by linarith only [B.slack_identity,t.2]⟩

theorem probe_gain [DecidableEq (Cells X)]
    (i : I) (z : B.peeled i = 0) (x y : Cells X)
    (hx : B.Q i x ≠ 0) (hy : B.Q i y ≠ 0)
    (diff : slope (B.Q i) B.rho (probe x y) ≠ 0) :
    0 < award (B.Q i) B.rho (probe x y) ∧
    (1-B.eps) * divg B.rho B.nu + B.slack + award (B.Q i) B.rho (probe x y)
      ≤ B.M - B.eta :=
  B.improvement i z _ (probe_total x y) (probe_fixed x y) (probe_supported i hx hy) diff

/-- Any anchor on the row works. If additivity fails, one probe using
that anchor witnesses the failure and hence earns the stated award. -/
theorem detect [DecidableEq (Cells X)] (i : I) (x : Cells X)
    (ne : ¬ B.Local i (fun c => Real.log (B.rho c) - Real.log (B.nu c))) :
    ∃ y, B.Q i y ≠ 0 ∧ slope (B.Q i) B.rho (probe x y) ≠ 0 := by
  by_contra! h
  let f := fun c => Real.log (B.rho c) - Real.log (B.Q i c)
  have q : B.Local i (fun c => -f c) := by
    refine ⟨-f x,fun j a => f x - f (Function.update x j a),?_⟩
    intro y hy
    have e : ∑ c, probe x y c * f c = 0 := h y hy
    rw [probe_sum] at e
    simp only [sum_sub_distrib] at e ⊢
    linarith only [e]
  apply ne
  have e : (fun c => Real.log (B.rho c) - Real.log (B.nu c)) =
      fun c => (Real.log (B.Q i c) - Real.log (B.nu c)) - - f c := by
    ext; dsimp [f]; ring
  rw [e]
  exact (B.local_reference i).sub q

theorem witness [DecidableEq (Cells X)] (i : I) (z : B.peeled i = 0)
    (x : Cells X) (hx : B.Q i x ≠ 0)
    (ne : ¬ B.Local i (fun c => Real.log (B.rho c) - Real.log (B.nu c))) :
    ∃ y, B.Q i y ≠ 0 ∧ 0 < award (B.Q i) B.rho (probe x y) ∧
      (1-B.eps) * divg B.rho B.nu + B.slack + award (B.Q i) B.rho (probe x y)
        ≤ B.M - B.eta := by
  obtain ⟨y,hy,d⟩ := B.detect i x ne
  exact ⟨y,hy,B.probe_gain i z x y hx hy d⟩

end Model
end Peel
