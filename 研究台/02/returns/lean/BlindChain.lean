/-
SPDX-License-Identifier: Apache-2.0
A trace-blind counterexample at every positive hidden dimension.
-/
import Trace
namespace HiddenReturns.BlindChain
noncomputable section
open Matrix Blocks Module

abbrev I (h : ℕ) := Fin (h+2)
abbrev Mat (h : ℕ) := Matrix (I h) (I h) ℂ
def mask (h : ℕ) (i : I h) : ℂ := if i.val = 0 ∨ i.val = h+1 then 1 else 0
def P (h : ℕ) : Mat h := diagonal (mask h)
def jump (h k : ℕ) : Mat h := of fun i j => if i.val + k = j.val then 1 else 0
def A (h : ℕ) (_ : Unit) : Mat h := jump h 1
def last (h : ℕ) : I h := Fin.last (h+1)

theorem bit (h : ℕ) (i : I h) : mask h i = 0 ∨ mask h i = 1 := by
  unfold mask
  split <;> simp

theorem proj (h : ℕ) : P h * P h = P h := by
  rw [P, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rcases bit h i with z|z <;> simp [z]

theorem upper (h : ℕ) (a : Unit) : (A h a).BlockTriangular id := by
  intro i j hji
  change j.val < i.val at hji
  simp [A, jump, show i.val + 1 ≠ j.val by omega]

theorem jump_mul (h k l : ℕ) : jump h k * jump h l = jump h (k+l) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hit : i.val + k < h+2
  · let r : I h := ⟨i.val+k,hit⟩
    rw [Finset.sum_eq_single r]
    · simp [jump, r, Nat.add_assoc]
    · intro b _ ne
      have bad : i.val + k ≠ b.val := fun eq => ne (Fin.ext eq.symm)
      simp [jump, bad]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [jump, show i.val + (k+l) ≠ j.val by omega]
    · intro b _
      simp [jump, show i.val + k ≠ b.val by omega]

theorem walk (h : ℕ) (w : List Unit) : (w.map (A h)).prod = jump h w.length := by
  induction w with
  | nil =>
    ext i j
    simp [jump, Matrix.one_apply, Fin.val_inj]
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,ih,A,jump_mul,List.length_cons, Nat.add_comm 1]

theorem erased (h k : ℕ) (hk : 0 < k) (ne : k ≠ h+1) :
    P h * jump h k * P h = 0 := by
  ext i j
  rw [P, Matrix.mul_diagonal,Matrix.diagonal_mul, Matrix.zero_apply]
  simp only [jump, of_apply,mask]
  split_ifs <;> simp
  omega

theorem early_zero (h : ℕ) (hh : 0 < h) (a : Unit) (w : List Unit) :
    early (P h) (A h) (a::w) = 0 := by
  rw [early_cons (proj h), A, erased h 1 (by decide) (by omega),zero_mul]

theorem first_and_only (h : ℕ) (hh : 0 < h) (w : List Unit) :
    late (P h) (A h) w ≠ early (P h) (A h) w ↔ w.length = h+1 := by
  cases w with
  | nil => simp [late,early]
  | cons a w =>
    rw [early_zero h hh, late, walk]
    constructor
    · intro bad
      exact of_not_not fun ne => bad (erased h _ (by simp) ne)
    · intro eq bad
      rw [eq] at bad
      have ev : (P h * jump h (h+1) * P h) 0 (last h) = 0 :=
        congrArg (fun X : Mat h => X 0 (last h)) bad
      simp [P,mask,jump,last] at ev

theorem visible_apply (h : ℕ) (f : I h → ℂ) (i : I h) :
    endo (P h) f i = mask h i * f i :=
  by
    rw [endo,Matrix.toLinAlgEquiv'_apply,P]
    exact Matrix.mulVec_diagonal (mask h) f i

theorem dim (h : ℕ) : finrank ℂ (LinearMap.ker (endo (P h))) = h := by
  let eval : (I h → ℂ) →ₗ[ℂ] ℂ × ℂ :=
    (LinearMap.proj (0 : I h)).prod (LinearMap.proj (last h))
  have he : Function.Surjective eval := by
    rintro ⟨a,b⟩
    refine ⟨fun i => if i.val = 0 then a else b, ?_⟩
    simp [eval,last]
  have eq : LinearMap.ker (endo (P h)) = LinearMap.ker eval := by
    ext f
    simp only [LinearMap.mem_ker]
    change endo (P h) f = 0 ↔ (f 0, f (last h)) = (0,0)
    constructor
    · intro hz
      have u := congrFun hz 0
      have v := congrFun hz (last h)
      simp [visible_apply,mask,last] at u v
      simp [u,v,last]
    · intro hz
      have u : f 0 = 0 := congrArg Prod.fst hz
      have v : f (last h) = 0 := congrArg Prod.snd hz
      ext i
      rw [visible_apply]
      by_cases x : i.val = 0
      · rw [show i = 0 from Fin.ext x, u, mul_zero, Pi.zero_apply]
      by_cases y : i.val = h+1
      · rw [show i = last h from Fin.ext y, v, mul_zero, Pi.zero_apply]
      simp [mask,x,y]
  have fact := LinearMap.finrank_range_add_finrank_ker eval
  rw [LinearMap.range_eq_top.mpr he,finrank_top,finrank_prod,finrank_self,finrank_pi] at fact
  simp only [I,Fintype.card_fin] at fact
  rw [eq]
  exact Nat.add_left_cancel (fact.trans (show h+2 = 1+1+h by omega))

/-- Zero trace error at *every* time, but full error at exactly h+1. -/
theorem sharp (h : ℕ) (hh : 0 < h) :
    P h * P h = P h ∧ finrank ℂ (LinearMap.ker (endo (P h))) = h ∧
    (∀ C : Mat h, C.BlockTriangular id → ∀ w : List Unit,
      trace (C * late (P h) (A h) w) = trace (C * early (P h) (A h) w)) ∧
    (∀ w : List Unit, late (P h) (A h) w ≠ early (P h) (A h) w ↔ w.length = h+1) :=
  by
    refine ⟨proj h,dim h,?_,first_and_only h hh⟩
    intro C hc w
    simpa only [Function.comp_id, P] using
      blind (id : I h → I h) (mask h) (bit h) (A h) (upper h) C hc w

end
end HiddenReturns.BlindChain
