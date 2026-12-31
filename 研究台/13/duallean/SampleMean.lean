/-
SPDX-License-Identifier: Apache-2.0
Uniform finite sample means under the product clock. Only truncated variables
will be required to have a second moment.
-/
import ClockMoment
import Mathlib.Probability.Independence.Integration
open ProbabilityTheory Filter MeasureTheory

open Finset RankRead RankRead.Law
noncomputable section
namespace DualClock

variable {n : ℕ} [NeZero n]

def avg (n : ℕ) (f : ℝ → ℝ) (ω : Sample n) := (n:ℝ)⁻¹ * ∑ i, f (ω i)

theorem nat_pos (n : ℕ) [NeZero n] : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

omit [NeZero n] in
theorem coord_int {f : ℝ → ℝ} (hf : Integrable f raw) (i : Fin n) :
    Integrable (fun ω => f (ω i)) (clock n) :=
  integrable_comp_eval (μ := fun _ => raw) (i := i) hf

omit [NeZero n] in
theorem coord_mean {f : ℝ → ℝ} (hf : Integrable f raw) (i : Fin n) :
    (∫ ω, f (ω i) ∂clock n) = ∫ x, f x ∂raw :=
  integral_comp_eval (μ := fun _ => raw) (i := i) hf.aestronglyMeasurable

omit [NeZero n] in
theorem avg_int {f : ℝ → ℝ} (hf : Integrable f raw) :
    Integrable (avg n f) (clock n) :=
  (integrable_finsetSum univ (fun i _ => coord_int hf i)).const_mul _

theorem avg_mean {f : ℝ → ℝ} (hf : Integrable f raw) :
    (∫ ω, avg n f ω ∂clock n) = ∫ x, f x ∂raw := by
  unfold avg
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => coord_int hf i)]
  simp only [coord_mean hf,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (nat_pos n).ne']

theorem avg_pos {f : ℝ → ℝ} (hf : ∀ x, 0 < f x) (ω : Sample n) :
    0 < avg n f ω :=
  mul_pos (inv_pos.mpr (nat_pos n)) (sum_pos (fun _ _ => hf _) univ_nonempty)

omit [NeZero n] in
theorem cross_zero {f : ℝ → ℝ} (hf : Integrable f raw)
    (h0 : (∫ x, f x ∂raw) = 0) {i j : Fin n} (hij : i ≠ j) :
    Integrable (fun ω => f (ω i)*f (ω j)) (clock n) ∧
    (∫ ω, f (ω i)*f (ω j) ∂clock n) = 0 := by
  have h := (iIndepFun_pi (X := fun _ : Fin n => f) (μ := fun _ => raw)
    (fun _ => hf.aemeasurable)).indepFun hij
  have hi := coord_int hf i
  have hj := coord_int hf j
  refine ⟨h.integrable_mul hi hj,?_⟩
  exact (h.integral_mul_eq_mul_integral hi.aestronglyMeasurable hj.aestronglyMeasurable).trans
    (show (∫ ω, f (ω i) ∂clock n) * (∫ ω, f (ω j) ∂clock n) = 0 from
      by rw [coord_mean hf, h0, zero_mul])

theorem second_moment {f : ℝ → ℝ} (hf : Integrable f raw)
    (h₂ : Integrable (fun x => f x ^ 2) raw) (h0 : (∫ x, f x ∂raw) = 0) :
    Integrable (fun ω => avg n f ω ^ 2) (clock n) ∧
    (∫ ω, avg n f ω ^ 2 ∂clock n) = (∫ x, f x ^ 2 ∂raw) / n := by
  let B := ∫ x, f x ^ 2 ∂raw
  let g := fun (i j : Fin n) (ω : Sample n) => f (ω i)*f (ω j)
  have hi (i j) : Integrable (g i j) (clock n) ∧
      (∫ ω, g i j ω ∂clock n) = if i = j then B else 0 := by
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      have he : g i i = fun ω => f (ω i)^2 := by funext ω; rw [sq]
      rw [he]
      exact ⟨coord_int h₂ _,coord_mean h₂ _⟩
    rw [ite_eq_right h]
    exact cross_zero hf h0 h
  have hs (i) : Integrable (fun ω => ∑ j, g i j ω) (clock n) :=
    integrable_finsetSum _ fun j _ => (hi i j).1
  have he (ω : Sample n) : avg n f ω ^ 2 =
      ((n:ℝ)⁻¹)^2 * ∑ i, ∑ j, g i j ω := by
    rw [avg,mul_pow,sq (∑ i, f (ω i)),sum_mul]
    simp only [g,mul_sum]
  simp_rw [he]
  refine ⟨(integrable_finsetSum univ (fun i _ => hs i)).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum univ (fun i _ => hs i)]
  have he' (i : Fin n) : (∫ ω, ∑ j, g i j ω ∂clock n) = B := by
    rw [integral_finsetSum univ (fun j _ => (hi i j).1)]
    simp only [fun j => (hi i j).2,Fintype.sum_ite_eq]
  simp only [he',sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ = B / n
  have hp := nat_pos n
  field_simp

end DualClock
