/-
SPDX-License-Identifier: Apache-2.0
The cyclic construction has an exact failure probability for arbitrary rates.
Its largest rates attain 2^k times the least label probability.
-/
import Construction

open Finset Function
noncomputable section
namespace CubeTest

namespace Cyclic
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (f : I ≃ (J → Bool)) (W : J → Law Bool) (r : ∀ j, Rate (W j))

omit [DecidableEq J] in
theorem failure_iff [Nonempty J] (x : J → Draw) :
    (univ.filter fun i => ∀ j, i ∈ (model f W r).S j (x j)).card ≠ 1 ↔
      ∀ j, (x j).1 = true := by
  constructor
  · intro h j
    by_contra e
    obtain ⟨u,hu,un⟩ := unique_label f W r x j (Bool.eq_false_iff.mpr e)
    apply h
    refine card_eq_one.mpr ⟨u,?_⟩
    ext i
    rw [mem_singleton,mem_filter,and_iff_right (mem_univ _)]
    exact ⟨un i,fun g => g.symm ▸ hu⟩
  · intro h e
    obtain ⟨i,hi⟩ := card_eq_one.mp e
    let w := fun j => (x j).2
    have t (a : I) : mixed (fun _ => true) (f a) = w ↔ a = i := by
      rw [show a = i ↔ a ∈ ({i} : Finset I) from mem_singleton.symm, ← hi]
      simp [model, h, mixed, w, funext_iff]
    apply no_singleton w
    refine ⟨f i,(t i).mpr rfl,?_⟩
    intro u hu
    obtain ⟨a,rfl⟩ := f.surjective u
    exact congrArg f ((t a).mp hu)

theorem failure [Nonempty J] :
    (model f W r).failure = ∏ j, (2 * (r j).θ) := by
  let a := fun j (x : Draw) => (changed (W j) (r j)).w x * if x.1 then 1 else 0
  calc
    _ = ∑ x : J → Draw, ∏ j, a j (x j) := by
      unfold Raw.failure
      refine sum_congr rfl fun x _ => ?_
      simp only [a, prod_mul_distrib, prod_boole, mem_univ, forall_const, failure_iff]
      rfl
    _ = ∏ j, ∑ b, a j b := (Fintype.prod_sum a).symm
    _ = _ := prod_congr rfl fun j _ => changed_mass (W j) (r j)

theorem failure_pos [Nonempty J] : 0 < (model f W r).failure := by
  rw [failure]
  exact prod_pos fun j _ => mul_pos (by norm_num) (r j).pos

theorem largest_failure [Nonempty J] :
    ∃ i, (∀ u, (model f W (fun j => largest (W j))).marginal i ≤
        (model f W (fun j => largest (W j))).marginal u) ∧
      (model f W (fun j => largest (W j))).failure =
        2 ^ Fintype.card J * (model f W (fun j => largest (W j))).marginal i := by
  have h (j : J) : ∃ b, (W j).w b = (largest (W j)).θ := by
    rcases le_total ((W j).w true) ((W j).w false) with a|a
    · exact ⟨true,(min_eq_left a).symm⟩
    · exact ⟨false,(min_eq_right a).symm⟩
  choose v hv using h
  obtain ⟨i,hi⟩ := f.surjective v
  refine ⟨i,fun u => ?_,?_⟩
  · rw [marginal, marginal,hi]
    apply prod_le_prod₀ (fun j _ => ((W j).pos _).le)
    exact fun j _ => by rw [hv]; exact (largest _).cap _
  · rw [marginal, failure, prod_mul_distrib, prod_const,card_univ, hi]
    simp only [hv]

end Cyclic

/-- The output law is fixed before the two independent families are chosen.
Only finite raw alphabets are quantified over. -/
def Obstruction (J : Type) [Fintype J] [DecidableEq J] {I : Type}
    [Fintype I] [DecidableEq I] (p : I → ℝ) : Prop :=
  ∃ (X Y : J → Type) (_ : ∀ j, Fintype (X j)) (_ : ∀ j, Fintype (Y j))
    (R : Raw I X Y), R.Matched ∧ R.Proper ∧ 0 < R.failure ∧ ∀ i, p i = R.marginal i

theorem threshold_iff {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty J] (p : I → ℝ) (n : Fintype.card I = 2 ^ Fintype.card J) :
    Obstruction J p ↔ ∃ (f : I ≃ (J → Bool)) (W : J → Law Bool),
      ∀ i, p i = ∏ j, (W j).w (f i j) := by
  constructor
  · rintro ⟨X,Y,fX,fY,R,m,h,b,pm⟩
    exact (R.threshold p pm m h b).2 n
  · rintro ⟨f,W,pm⟩
    let r := fun j => Cyclic.largest (W j)
    exact ⟨_,_,inferInstance,inferInstance,Cyclic.model f W r,Cyclic.matched f W r,
      Cyclic.proper f W r,Cyclic.failure_pos f W r,fun i =>
        (pm i).trans (Cyclic.marginal f W r i).symm⟩

end CubeTest
