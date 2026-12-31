/-
SPDX-License-Identifier: Apache-2.0
For a fixed label law, the multiset of smaller binary probabilities is
independent of the choice of coding, as is the number of fair coordinates.
-/
import Odds

open Finset Function
noncomputable section
namespace CubeTest

namespace Bias

def high (p : Law Bool) : ℝ := max (p.w true) (p.w false)
def low (p : Law Bool) : ℝ := min (p.w true) (p.w false)
def ratio (p : Law Bool) : ℝ := low p / high p

theorem high_pos (p : Law Bool) : 0 < high p := (p.pos true).trans_le (le_max_left _ _)

theorem ratio_pos (p : Law Bool) : 0 < ratio p :=
  div_pos (lt_min (p.pos _) (p.pos _)) (high_pos p)

theorem ratio_cap (p : Law Bool) : ratio p ≤ 1 :=
  (div_le_one (high_pos p)).mpr min_le_max

theorem ratio_iff (p : Law Bool) (a : ℝ) : ratio p = a / (1-a) ↔ low p = a := by
  have e : low p + high p = 1 := by
    rw [low,high,min_add_max]
    simpa using p.total
  have g := high_pos p
  by_cases h : 1 - a = 0
  · rw [h,div_zero]
    exact iff_of_false (ratio_pos p).ne' (by linarith)
  rw [ratio, div_eq_div_iff g.ne' h]
  constructor
  · intro d
    linarith only [d, congrArg (fun x => a*x) e]
  · intro d
    rw [← d,show 1-low p = high p by linarith]

theorem bit_sum (p : Law Bool) (s : ℕ) :
    (∑ b, (p.w b)^s) = (high p)^s * (1 + ratio p ^ s) := by
  have t : (∑ b, (p.w b)^s) = high p ^ s + low p ^ s := by
    rcases le_total (p.w true) (p.w false) with h|h
    · simp [high,low,min_eq_left h,max_eq_right h,add_comm]
    · simp [high,low,min_eq_right h,max_eq_left h]
  rw [t,ratio,div_pow,mul_add,mul_one,mul_div_cancel₀ _ (pow_ne_zero _ (high_pos p).ne')]

variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

omit [Fintype I] [DecidableEq J] in
theorem largest (p : I → ℝ) (f : I ≃ (J → Bool)) (W : J → Law Bool)
    (hp : ∀ i, p i = ∏ j, (W j).w (f i j)) :
    IsGreatest (Set.range p) (∏ j, high (W j)) := by
  constructor
  · have h (j : J) : ∃ b, (W j).w b = high (W j) := by
      rcases le_total ((W j).w true) ((W j).w false) with a|a
      · exact ⟨false,(max_eq_right a).symm⟩
      · exact ⟨true,(max_eq_left a).symm⟩
    choose v hv using h
    obtain ⟨i,hi⟩ := f.surjective v
    exact ⟨i,by rw [hp,hi]; simp only [hv]⟩
  · rintro _ ⟨i,rfl⟩
    rw [hp]
    apply prod_le_prod₀ fun j _ => ((W j).pos _).le
    exact fun j _ => by cases (f i j); exact le_max_right _ _; exact le_max_left _ _

theorem moments (p : I → ℝ) (f : I ≃ (J → Bool)) (W : J → Law Bool)
    (hp : ∀ i, p i = ∏ j, (W j).w (f i j)) (s : ℕ) :
    (∑ i, (p i)^s) =
    (∏ j, high (W j))^s * ∏ j, (1 + ratio (W j)^s) := by
  calc
    _ = ∑ i, ∏ j, ((W j).w (f i j))^s := by simp only [hp,prod_pow]
    _ = ∑ x : J → Bool, ∏ j, ((W j).w (x j))^s :=
      Equiv.sum_comp f (fun x => ∏ j, ((W j).w (x j))^s)
    _ = ∏ j, ∑ b, ((W j).w b)^s := (Fintype.prod_sum (fun j b => ((W j).w b)^s)).symm
    _ = _ := by simp only [bit_sum,prod_mul_distrib,prod_pow]

/-- Equality of the multiplicity of every smaller probability. No relabeling
of a possibly large joint alphabet is computed or searched for. -/
theorem unique (p : I → ℝ)
    (f : I ≃ (J → Bool)) (W : J → Law Bool) (hp : ∀ i, p i = ∏ j, (W j).w (f i j))
    (g : I ≃ (K → Bool)) (V : K → Law Bool) (hq : ∀ i, p i = ∏ j, (V j).w (g i j))
    (a : ℝ) :
    (univ.filter fun j => low (W j) = a).card =
    (univ.filter fun j => low (V j) = a).card := by
  have e := (largest p f W hp).unique (largest p g V hq)
  have h (s : ℕ) : (∏ j, (1 + ratio (W j)^s)) = ∏ l, (1 + ratio (V l)^s) := by
    have t := (moments p f W hp s).symm.trans (moments p g V hq s)
    rw [e] at t
    exact mul_left_cancel₀ (pow_ne_zero _ (prod_pos (fun j _ => high_pos (V j))).ne') t
  simpa only [ratio_iff] using recover (fun j => ratio (W j)) (fun j => ratio (V j))
    (fun j => ratio_pos _) (fun j => ratio_cap _)
    (fun j => ratio_pos _) (fun j => ratio_cap _) univ univ h (a/(1-a))

end Bias
end CubeTest
