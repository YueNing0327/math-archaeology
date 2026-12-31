/-
SPDX-License-Identifier: Apache-2.0
Prescribe precisely one word on which letterwise projection fails.
-/
import BlindChain

namespace HiddenReturns.Needle
noncomputable section
open Matrix Blocks BlindChain
variable {S : Type} [DecidableEq S]

def pattern (a : ℕ → S) (i k : ℕ) : List S := (List.range' i k).map a

def M (h : ℕ) (a : ℕ → S) (s : S) : Mat h :=
  of fun i j => if i.val + 1 = j.val ∧ a i.val = s then 1 else 0

theorem upper (h : ℕ) (a : ℕ → S) (s : S) : (M h a s).BlockTriangular id := by
  intro i j hji
  change j.val < i.val at hji
  simp [M, show i.val + 1 ≠ j.val by omega]

omit [DecidableEq S] in
theorem pattern_length (a : ℕ → S) (i k : ℕ) : (pattern a i k).length = k := by
  simp [pattern]

omit [DecidableEq S] in
theorem pattern_step (a : ℕ → S) (i k : ℕ) :
    pattern a i (k+1) = a i :: pattern a (i+1) k := by
  simp [pattern,List.range'_succ]

theorem walk (h : ℕ) (a : ℕ → S) (w : List S) (i j : I h) :
    (w.map (M h a)).prod i j =
      if i.val + w.length = j.val ∧ pattern a i.val w.length = w then 1 else 0 := by
  induction w generalizing i with
  | nil => simp [pattern, Matrix.one_apply, Fin.val_inj]
  | cons s w ih =>
    rw [List.map_cons,List.prod_cons,Matrix.mul_apply]
    by_cases hit : i.val + 1 < h+2
    · let r : I h := ⟨i.val+1,hit⟩
      rw [Finset.sum_eq_single r]
      · rw [ih, List.length_cons, pattern_step]
        have hlen : i.val + (w.length + 1) = i.val + 1 + w.length := by omega
        by_cases hx : a i.val = s
        · simp [M,r,hx,hlen]
        · simp [M,r,hx]
      · intro b _ ne
        have bad : i.val + 1 ≠ b.val := fun eq => ne (Fin.ext eq.symm)
        simp [M, bad]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [show i.val + (w.length+1) ≠ j.val by omega]
      · intro b _
        simp [M, show i.val + 1 ≠ b.val by omega]

theorem timed (h : ℕ) (a : ℕ → S) {w : List S} (pos : 0 < w.length) :
    late (P h) (M h a) w = 0 ↔ w ≠ pattern a 0 (h+1) := by
  constructor
  · intro z e
    have ev : late (P h) (M h a) w 0 (last h) = 0 :=
      congrArg (fun X : Mat h => X 0 (last h)) z
    rw [late, P, Matrix.mul_diagonal, Matrix.diagonal_mul, walk] at ev
    simp [e, pattern_length, last, mask] at ev
  · intro ne
    ext i j
    rw [late, P, Matrix.mul_diagonal, Matrix.diagonal_mul, walk, Matrix.zero_apply]
    simp only [mask]
    split_ifs with hi step hj <;> simp
    have u : i.val = 0 := by omega
    have len : w.length = h+1 := by omega
    exact ne (by rw [← len,← u]; exact step.2.symm)

theorem erased (h : ℕ) (hh : 0 < h) (a : ℕ → S) (s : S) (w : List S) :
    early (P h) (M h a) (s::w) = 0 := by
  have ne : [s] ≠ pattern a 0 (h+1) := by
    intro eq
    have r := congrArg List.length eq
    rw [pattern_length,List.length_singleton] at r
    omega
  have z := (timed h a (w:=[s]) (by simp)).mpr ne
  simp only [late,List.map_cons,List.map_nil,List.prod_singleton] at z
  rw [early_cons (proj h), z, zero_mul]

theorem exact_word (h : ℕ) (hh : 0 < h) (a : ℕ → S) (w : List S) :
    late (P h) (M h a) w = early (P h) (M h a) w ↔ w ≠ pattern a 0 (h+1) := by
  cases w with
  | nil =>
    have ne : ([] : List S) ≠ pattern a 0 (h+1) := by
      intro eq
      have := congrArg List.length eq
      rw [pattern_length,List.length_nil] at this
      omega
    simp [ne,late,early]
  | cons s w =>
    rw [erased h hh, timed h a (by simp)]

omit [DecidableEq S] in
theorem spelling (w : List S) (s : S) :
    pattern (fun k => w[k]?.getD s) 0 w.length = w := by
  apply List.ext_getElem
  · exact pattern_length _ _ _
  · intro k _ hk
    simp [pattern,List.getElem?_eq_getElem hk]

/-- A stronger lower bound even on a block triangular promise.
Every same-order block-triangular probe is blind, even on the single exceptional word. -/
theorem prescribed (w : List S) (hw : 2 ≤ w.length) :
    let h := w.length - 1
    ∃ F : S → Mat h,
      (∀ s, (F s).BlockTriangular id) ∧
      (∀ C : Mat h, C.BlockTriangular id → ∀ r : List S,
         trace (C * late (P h) F r) = trace (C * early (P h) F r)) ∧
      (∀ r, late (P h) F r = early (P h) F r ↔ r ≠ w) ∧
      (∀ r, Good (endo (P h)) (fun s => endo (F s)) r ↔ r ≠ w) := by
  intro h
  let a : ℕ → S := fun k => w[k]?.getD (w[0]'(by omega))
  have pat : pattern a 0 (h+1) = w := by
    rw [show h+1 = w.length by dsimp [h]; omega]
    exact spelling _ _
  have good (r : List S) :
      late (P h) (M h a) r = early (P h) (M h a) r ↔ r ≠ w := by
    rw [exact_word h (by dsimp [h]; omega),pat]
  refine ⟨M h a,upper h a,?_,good,fun r => (as_op (proj h) _ _).symm.trans (good r)⟩
  intro C hC r
  simpa only [Function.comp_id,P] using
    blind (id : I h → I h) (mask h) (bit h) (M h a) (upper h a) C hC r

end
end HiddenReturns.Needle
