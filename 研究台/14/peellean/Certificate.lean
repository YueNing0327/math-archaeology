/-
SPDX-License-Identifier: Apache-2.0
A dual certificate using a column subprobability. Additivity is required
only on the support of the individual label, and only for unpeeled rows.
-/
import Maximum

open Finset
noncomputable section
namespace Peel
namespace Model
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]
  {B : Model I X} {R : Table I X}

def Local (B : Model I X) (i : I) (f : Cells X → ℝ) : Prop :=
  ∃ a : ℝ, ∃ g : ∀ j, X j → ℝ, ∀ c, B.Q i c ≠ 0 → f c = a + ∑ j, g j (c j)

def AdditiveResidual (B : Model I X) : Prop :=
  ∀ i, B.peeled i = 0 → B.Local i (fun c => Real.log (B.rho c) - Real.log (B.nu c))

omit [DecidableEq J] in
theorem Local.sub {i : I} {f g : Cells X → ℝ} (hf : B.Local i f) (hg : B.Local i g) :
    B.Local i (fun c => f c - g c) := by
  obtain ⟨a,u,hu⟩ := hf
  obtain ⟨b,v,hv⟩ := hg
  refine ⟨a-b,fun j x => u j x - v j x, fun c e => ?_⟩
  dsimp only
  rw [hu c e,hv c e,sum_sub_distrib]
  ring

theorem Local.fixed {i : I} {f : Cells X → ℝ} {S : Table I X}
    (a : B.Local i f) (hr : B.Fits R) (hs : B.Fits S) :
    (∑ c, R i c * f c) = ∑ c, S i c * f c := by
  obtain ⟨b,g,h⟩ := a
  have val (T : Table I X) (ht : B.Fits T) :
      (∑ c, T i c * f c) = B.p i * b + ∑ j, (B.p i * ∑ x, B.P i j x * g j x) := by
    have step (c : Cells X) : T i c * f c = T i c * (b + ∑ j, g j (c j)) := by
      by_cases z : T i c = 0
      · simp [z]
      rw [h c (ht.ac z)]
    simp only [step,mul_add,sum_add_distrib,← sum_mul, ht.row]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by simpa only [mul_sum] using ht.test i j (g j)
  exact (val R hr).trans (val S hs).symm

theorem Fits.score_exact (h : B.Fits R) (a : Table I X)
    (e : ∀ i c, R i c = column R c * a i c) :
    conditional R = -∑ i, ∑ c, R i c * Real.log (a i c) := by
  have m (i : I) (c : Cells X) : R i c * Real.log (R i c) =
      R i c * Real.log (column R c) + R i c * Real.log (a i c) := by
    by_cases z : R i c = 0
    · simp [z]
    have q := e i c
    have nz := (h.positive_column (lt_of_le_of_ne (h.nn i c) (Ne.symm z))).ne'
    rw [q] at z ⊢
    rw [Real.log_mul nz (right_ne_zero_of_mul z),mul_add]
  have t : ∑ i, ∑ c, R i c * Real.log (column R c) =
      ∑ c, column R c * Real.log (column R c) := by
    rw [sum_comm]
    exact sum_congr rfl fun c _ => (sum_mul _ _ _).symm
  simp only [conditional,ent,m,sum_add_distrib,sum_neg_distrib,t]
  ring

variable (B)
theorem local_reference (i : I) :
    B.Local i (fun c => Real.log (B.Q i c) - Real.log (B.nu c)) := by
  refine ⟨Real.log (B.p i),fun j a => Real.log (B.P i j a) - Real.log (B.axis j a),
    fun c h => ?_⟩
  exact mul_left_cancel₀ h (B.feasible.log_ratio i c)

theorem residual_support (i : I) (z : B.peeled i = 0) (c : Cells X)
    (p : B.Q i c ≠ 0) : 0 < B.rho c := by
  rw [← B.star_column]
  apply B.star_fits.positive_column (i := i)
  simpa only [star,keep,z,zero_mul,sub_zero,add_zero] using
    lt_of_le_of_ne (B.feasible.nn i c) p.symm

def cert : Table I X := fun i c =>
  if B.peeled i = 0 then B.Q i c / B.rho c else B.Q i c / B.nu c

theorem cert_nonneg (i : I) (c : Cells X) : 0 ≤ B.cert i c := by
  unfold cert
  split
  · exact div_nonneg (B.feasible.nn _ _) (B.rho_nonneg c)
  · exact div_nonneg (B.feasible.nn _ _) (B.nu_pos c).le

theorem cert_pos (i : I) (c : Cells X) (p : B.Q i c ≠ 0) : 0 < B.cert i c := by
  have q := lt_of_le_of_ne (B.feasible.nn i c) p.symm
  unfold cert
  split
  · exact div_pos q (B.residual_support _ ‹_› _ p)
  · exact div_pos q (B.nu_pos c)

theorem cert_identity (flat : B.FlatOnChange) (i : I) (c : Cells X) :
    B.star i c = B.rho c * B.cert i c := by
  unfold star keep cert
  by_cases z : B.peeled i = 0
  · simp only [z,zero_mul,sub_zero,add_zero,ite_true]
    by_cases q : B.Q i c = 0
    · simp [q]
    exact (mul_div_cancel₀ _ (B.residual_support i z c q).ne').symm
  rw [ite_eq_right z]
  by_cases d : B.rho c = B.nu c
  · rw [d,sub_add_cancel,mul_div_cancel₀ _ (B.nu_pos c).ne']
  rw [flat i (lt_of_le_of_ne (B.peeled_nonneg i) (Ne.symm z)) c d,
    sub_self,zero_add,mul_div_cancel_right₀ _ (B.nu_pos c).ne',mul_comm]

theorem cert_sub (flat : B.FlatOnChange) (c : Cells X) : ∑ i, B.cert i c ≤ 1 := by
  by_cases z : B.rho c = 0
  · apply le_trans _ B.eps_range.2
    refine sum_le_sum fun i _ => ?_
    unfold cert
    split
    · simp [z,‹B.peeled i = 0›]
    · have p : 0 < B.peeled i := lt_of_le_of_ne (B.peeled_nonneg i) (Ne.symm ‹_›)
      rw [flat i p c (by rw [z]; exact (B.nu_pos c).ne),mul_div_cancel_right₀ _ (B.nu_pos c).ne']
  · have t : B.rho c * (∑ i, B.cert i c) = B.rho c * 1 := by
      rw [mul_sum,mul_one]
      simp only [← B.cert_identity flat]
      exact congrFun B.star_column c
    exact (mul_left_cancel₀ z t).le

theorem cert_local (h : B.AdditiveResidual) (i : I) :
    B.Local i (fun c => Real.log (B.cert i c)) := by
  by_cases z : B.peeled i = 0
  · obtain ⟨a,g,e⟩ := (B.local_reference i).sub (h i z)
    refine ⟨a,g,fun c p => ?_⟩
    dsimp only
    rw [← e c p,cert,ite_eq_left z,Real.log_div p (B.residual_support i z c p).ne']
    ring
  · obtain ⟨a,g,e⟩ := B.local_reference i
    refine ⟨a,g,fun c p => ?_⟩
    dsimp only
    rw [cert,ite_eq_right z,Real.log_div p (B.nu_pos c).ne']
    exact e c p

theorem equality_of_tests (flat : B.FlatOnChange) (h : B.AdditiveResidual) :
    B.M - B.eta = (1-B.eps) * divg B.rho B.nu := by
  have best : B.M ≤ conditional B.star := by
    apply B.M_le
    intro T t
    apply (t.score_bound B.cert B.cert_nonneg (B.cert_sub flat)
      (fun i c p => B.cert_pos i c (t.ac p.ne'))).trans
    rw [B.star_fits.score_exact B.cert (by rw [B.star_column]; exact B.cert_identity flat)]
    exact le_of_eq (congrArg Neg.neg (sum_congr rfl fun i _ => (B.cert_local h i).fixed t B.star_fits))
  rw [best.antisymm (B.le_M B.star_fits)]
  exact B.star_exact.mpr flat

end Model
end Peel
