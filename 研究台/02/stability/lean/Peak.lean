/-
SPDX-License-Identifier: Apache-2.0
The worst coefficient over all lengths, with the integer tie handled.
-/
import Adjoint
import Mathlib.Algebra.Order.Floor.Semiring

namespace DeskStability
noncomputable section

def factor (ρ : ℝ) (n : ℕ) := (n.choose 2 : ℝ) * ρ^(n-2)
def peak (ρ : ℝ) := max 2 ⌈(1+ρ)/(1-ρ)⌉₊

private theorem twice (n : ℕ) :
    2 * ((n+2).choose 2 : ℝ) = (n+2)*(n+1 : ℝ) := by
  induction n with
  | zero => norm_num [Nat.choose]
  | succ n ih =>
    have step : Nat.choose (n+2+1) 2 = n+2 + Nat.choose (n+2) 2 := by
      rw [Nat.choose_succ_left (n+2) 2 (by decide),Nat.choose_one_right]
    change 2 * ((n+2+1).choose 2 : ℝ) = _
    rw [step, Nat.cast_add, mul_add, ih]
    push_cast
    ring

theorem change_formula (ρ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    2 * (factor ρ (n+1) - factor ρ n) =
      (n : ℝ) * ρ^(n-2) * ((1+ρ)-n*(1-ρ)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : m+2+1=m+1+2 := rfl
  rw [h]
  unfold factor
  rw [mul_sub,← mul_assoc,← mul_assoc (2:ℝ) ((m+2).choose 2 : ℝ),twice,twice]
  simp only [Nat.add_sub_cancel,pow_succ]
  push_cast
  ring

private theorem left {ρ : ℝ} (hr : 0 ≤ ρ) (hlt : ρ < 1) {n : ℕ} (hn : n < peak ρ) :
    factor ρ n ≤ factor ρ (n+1) := by
  match n with
  | 0 => simp [factor,Nat.choose]
  | 1 => simp [factor,Nat.choose]
  | m+2 =>
    have hl : m+2 < ⌈(1+ρ)/(1-ρ)⌉₊ := (lt_max_iff.mp hn).resolve_left (by omega)
    have h : ((m+2 : ℕ) : ℝ) * (1-ρ) ≤ 1+ρ :=
      ((lt_div_iff₀ (sub_pos.mpr hlt)).mp (Nat.lt_ceil.mp hl)).le
    have hs := change_formula ρ (n:=m+2) (by omega)
    have hprod := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (m+2))
      (pow_nonneg hr (m+2-2))) (sub_nonneg.mpr h)
    rw [← hs] at hprod
    linarith

private theorem right {ρ : ℝ} (hr : 0 ≤ ρ) (hlt : ρ < 1) {n : ℕ} (hn : peak ρ ≤ n) :
    factor ρ (n+1) ≤ factor ρ n := by
  have he := max_le_iff.mp hn
  have h : 1+ρ ≤ (n : ℝ)*(1-ρ) :=
    (div_le_iff₀ (sub_pos.mpr hlt)).mp (Nat.ceil_le.mp he.2)
  have hprod := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
    (pow_nonneg hr (n-2))) (sub_nonpos.mpr h)
  rw [← change_formula ρ he.1] at hprod
  linarith

theorem worst_length {ρ : ℝ} (hr : 0 ≤ ρ) (hlt : ρ < 1) (n : ℕ) :
    factor ρ n ≤ factor ρ (peak ρ) := by
  rcases le_total n (peak ρ) with hn|hn
  · suffices H : ∀ k, n ≤ k → k ≤ peak ρ → factor ρ n ≤ factor ρ k from
      H _ hn le_rfl
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro; exact le_rfl
    | succ j _ ih =>
      intro h
      exact (ih (by omega)).trans (left hr hlt h)
  · induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n h ih => exact (right hr hlt h).trans ih

theorem peak_tie {ρ : ℝ} {n : ℕ} (hn : 2 ≤ n) (he : 1+ρ = (n:ℝ)*(1-ρ)) :
    factor ρ (n+1) = factor ρ n := by
  have h := change_formula ρ hn
  rw [he,sub_self,mul_zero] at h
  linarith

theorem adjoint_uniform {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] {P : A}
    (hp : P*P=P) (hs : star P=P) {ρ ε : ℝ} (hr : 0 ≤ ρ) (hlt : ρ < 1)
    (he : 0 ≤ ε) (w : List A)
    (h : ∀ x ∈ w, ‖x‖ ≤ ρ ∧ ‖err P [x,star x]‖ ≤ ε ∧ ‖err P [star x,x]‖ ≤ ε) :
    ‖late P w - early P w‖ ≤ factor ρ (peak ρ) * ε :=
  (adjoint hp hs hr he w h).trans (mul_le_mul_of_nonneg_right (worst_length hr hlt _) he)

end
end DeskStability
