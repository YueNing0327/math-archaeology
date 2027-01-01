/-
SPDX-License-Identifier: Apache-2.0
A genuine two-sided first variation on a single supported row. No logarithm
is differentiated at zero: entries which vanish have zero velocity.
-/
import Certificate

open Filter Topology
open Finset
noncomputable section
namespace Peel

def shift {A : Type} (v d : A → ℝ) (s : ℝ) : A → ℝ := fun a => v a + s * d a

theorem ent_derivative {A : Type} [Fintype A] (v d : A → ℝ)
    (support : ∀ a, d a ≠ 0 → 0 < v a) :
    HasDerivAt (fun s => ent (shift v d s)) (-(∑ a, (Real.log (v a)+1) * d a)) 0 := by
  apply HasDerivAt.neg
  apply HasDerivAt.fun_sum
  intro a _
  by_cases h : d a = 0
  · simp only [shift,h,mul_zero,add_zero]
    exact hasDerivAt_const _ _
  let f := fun s : ℝ => v a + s * d a
  have zero : f 0 ≠ 0 := by simpa [f] using (support _ h).ne'
  have t := (Real.hasDerivAt_mul_log zero).comp (0:ℝ)
    (((hasDerivAt_id' (0:ℝ)).mul_const (d a)).const_add (v a))
  simpa only [f,zero_mul,add_zero,one_mul,Function.comp_def,shift] using t

namespace Model
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]
  {B : Model I X} {R : Table I X}

variable [DecidableEq I]

def move (R : Table I X) (i : I) (d : Cells X → ℝ) (s : ℝ) : Table I X :=
  fun a => if a = i then shift (R i) d s else R a

omit [Fintype J] [DecidableEq J] [∀ j, Fintype (X j)] in
theorem move_column (i : I) (d : Cells X → ℝ) (s : ℝ) :
    column (move R i d s) = shift (column R) d s := by
  ext c
  have h (a : I) : move R i d s a c = R a c + if a = i then s * d c else 0 := by
    by_cases e : a = i <;> simp [e,move,shift]
  simp [column,h,sum_add_distrib,shift]

theorem move_conditional (i : I) (d : Cells X → ℝ) (s : ℝ) :
    conditional (move R i d s) =
      (∑ a, ent (R a)) - ent (R i) + (ent (shift (R i) d s) - ent (shift (column R) d s)) := by
  have h (a : I) : ent (move R i d s a) = ent (R a) +
      if a = i then ent (shift (R i) d s) - ent (R i) else 0 := by
    by_cases e : a = i <;> simp [e,move]
  simp only [conditional,h,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,move_column]
  ring

theorem Fits.move_fits (h : B.Fits R) (i : I) (d : Cells X → ℝ)
    (zero : ∑ c, d c = 0)
    (fixed : ∀ j (g : X j → ℝ), ∑ c, d c * g (c j) = 0)
    (s : ℝ) (nn : ∀ c, 0 ≤ shift (R i) d s c) : B.Fits (move R i d s) := by
  refine ⟨?_,?_,?_⟩
  · intro a c
    by_cases e : a = i
    · simpa [move,e] using nn c
    · simpa [move,e] using h.nn a c
  · intro a
    by_cases e : a = i <;> simp [move,e,shift,sum_add_distrib,← mul_sum,h.row,zero]
  · intro a j g
    by_cases e : a = i
    · rw [e,move,ite_eq_left rfl]
      simp only [shift,add_mul,mul_assoc,sum_add_distrib,← mul_sum,h.test i j g,fixed j g,add_zero,mul_zero]
    · rw [move,ite_eq_right e,h.test]

theorem Fits.eventually_move (h : B.Fits R) (i : I) (d : Cells X → ℝ)
    (support : ∀ c, d c ≠ 0 → 0 < R i c)
    (zero : ∑ c, d c = 0)
    (fixed : ∀ j (g : X j → ℝ), ∑ c, d c * g (c j) = 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), B.Fits (move R i d s) := by
  have pos : ∀ᶠ s in 𝓝 (0:ℝ), ∀ c, 0 ≤ shift (R i) d s c := by
    apply eventually_all.mpr
    intro c
    by_cases z : d c = 0
    · exact Eventually.of_forall fun s => by simp [shift,z,h.nn]
    have p : Continuous (fun s : ℝ => shift (R i) d s c) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have t : 0 < shift (R i) d 0 c := by simpa [shift] using support c z
    exact (continuousAt_const.eventually_lt p.continuousAt t).mono fun _ q => q.le
  exact pos.mono fun s e => h.move_fits i d zero fixed s e

omit [DecidableEq I] in
theorem Fits.stationary (h : B.Fits R) (optimal : conditional R = B.M)
    (i : I) (d : Cells X → ℝ) (support : ∀ c, d c ≠ 0 → 0 < R i c)
    (zero : ∑ c, d c = 0)
    (fixed : ∀ j (g : X j → ℝ), ∑ c, d c * g (c j) = 0) :
    ∑ c, d c * (Real.log (column R c) - Real.log (R i c)) = 0 := by
  classical
  let f := fun s => ent (shift (R i) d s) - ent (shift (column R) d s)
  have m : IsLocalMax f 0 := by
    refine (h.eventually_move i d support zero fixed).mono fun s hs => ?_
    have v := B.le_M hs
    rw [move_conditional, ← optimal, conditional] at v
    have e (a : Cells X → ℝ) : shift a d 0 = a := by ext; simp [shift]
    show f s ≤ f 0
    unfold f
    rw [e,e]
    linarith only [v]
  have t := m.hasDerivAt_eq_zero ((ent_derivative _ _ support).fun_sub
    (ent_derivative _ _ (fun c e => h.positive_column (support c e))))
  have g (c : Cells X) : d c * (Real.log (column R c) - Real.log (R i c)) =
      (Real.log (column R c) + 1) * d c - (Real.log (R i c) + 1) * d c := by ring
  simp only [g,sum_sub_distrib]
  linarith only [t]

end Model
end Peel
