/-
SPDX-License-Identifier: Apache-2.0
Two independent ways to make traces informative again.
-/
import Trace

namespace HiddenReturns.Gates
noncomputable section
open Matrix Blocks
open scoped ComplexOrder

variable {I S : Type} [Fintype I] [DecidableEq I]
abbrev Mat (I : Type) := Matrix I I ℂ

theorem matrix_defect (P A B : Mat I) (hp : P * P = P) :
    P*(A*B)*P - (P*A*P)*(P*B*P) = P*A*(1-P)*B*P := by
  have ep : endo P * endo P = endo P := by rw [← map_mul,hp]
  apply endo.injective
  simp only [map_mul, map_sub,map_one]
  exact (Conjectures.GeneralizedRamanujan.HeckeCompressionDefect
    (I → ℂ) (endo P) (endo A) (endo B) ep).1

theorem gram (P : Mat I) (M : S → Mat I) (s t : S)
    (hp : P * P = P) (hs : Pᴴ = P) (ht : M t = (M s)ᴴ) :
    let D := (1-P) * M s * P
    trace (late P M [t,s]) - trace (early P M [t,s]) = trace (Dᴴ * D) := by
  intro D
  have early_two : early P M [t,s] = (P * M t * P) * (P * M s * P) := by
    rw [early_cons hp, early_cons hp]
    have r : early P M [] = P := by simp [early,hp]
    rw [r,mul_assoc (P*M s),hp]
  rw [early_two,late,List.map_cons,List.map_cons,List.map_nil,List.prod_cons,List.prod_singleton,
      ← Matrix.trace_sub,matrix_defect _ _ _ hp,ht]
  have q : (1-P)*(1-P) = (1-P) := by rw [sub_mul,one_mul,mul_sub,mul_one,hp,sub_self,sub_zero]
  unfold D
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,hs]
  have r : ∀ X : Mat I, (1-P) * ((1-P) * X) = (1-P) * X :=
    fun X => by rw [← mul_assoc, q]
  simp only [mul_assoc,r]

theorem no_escape (P : Mat I) (M : S → Mat I)
    (hp : P * P = P) (z : ∀ s, (1-P) * M s * P = 0) :
    ∀ w : List S, late P M w = early P M w := by
  have l (s) : P * M s * P = M s * P := by
    have t := z s
    rw [sub_mul,one_mul,sub_mul,sub_eq_zero] at t
    exact t.symm
  have both (w : List S) :
      P * (w.map M).prod * P = (w.map M).prod * P ∧
      early P M w = (w.map M).prod * P := by
    induction w with
    | nil => simp [early,hp]
    | cons s w ih =>
      let X := (w.map M).prod
      have proj : P * (X * P) = X * P := by
        rw [← mul_assoc]; exact ih.1
      have l' : P * (M s * P) = M s * P := by rw [← mul_assoc,l]
      have pv : M s * P * (X*P) = M s * (X*P) := by rw [mul_assoc,proj]
      rw [early_cons hp,List.map_cons,List.prod_cons,ih.2,l]
      change P * (M s * X) * P = M s * X * P ∧ M s * P * (X*P) = M s * X * P
      rw [mul_assoc P, mul_assoc (M s),pv]
      exact ⟨by rw [← pv, ← mul_assoc, l'],rfl⟩
  intro w
  exact (both w).1.trans (both w).2.symm

/-- With adjoints available, one length-two scalar check per letter suffices. -/
theorem adjoint_test (P : Mat I) (M : S → Mat I) (rev : S → S)
    (hp : P * P = P) (hs : Pᴴ = P) (ht : ∀ s, M (rev s) = (M s)ᴴ) :
    (∀ s, trace (late P M [rev s,s]) = trace (early P M [rev s,s])) ↔
    ∀ w : List S, late P M w = early P M w := by
  constructor
  · intro tr
    apply no_escape P M hp
    intro s
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [← gram P M s (rev s) hp hs (ht s),tr,sub_self]
  · intro ok s
    rw [ok]

omit [DecidableEq I] in
theorem one_contrast (D X : Mat I) (u v : I → ℂ)
    (e : D = vecMulVec u v) (l : D * X = X) (r : X * D = X) :
    X = trace X • D := by
  have tr : trace X = (v ᵥ* X) ⬝ᵥ u := by
    calc
      trace X = trace (D * X) := by rw [l]
      _ = _ := by rw [e,vecMulVec_mul,trace_vecMulVec,dotProduct_comm]
  calc
    X = D * X * D := by rw [l,r]
    _ = _ := by rw [e,vecMulVec_mul,vecMulVec_mul_vecMulVec,tr]; ext i j; simp [vecMulVec, mul_left_comm]

theorem stationary (P J : Mat I) (M : S → Mat I)
    (pj : P * J = J) (jp : J * P = J)
    (mj : ∀ s, M s * J = J) (jm : ∀ s, J * M s = J) (w : List S) :
    J * late P M w = J ∧ late P M w * J = J := by
  have aux : J * (w.map M).prod = J ∧ (w.map M).prod * J = J := by
    induction w with
    | nil => simp
    | cons s w ih =>
      rw [List.map_cons,List.prod_cons,← mul_assoc, jm, mul_assoc (M s), ih.1, ih.2,mj]
      exact ⟨rfl,rfl⟩
  unfold late
  rw [← mul_assoc J,← mul_assoc J,jp,aux.1,jp,mul_assoc _ P J,pj,
      mul_assoc P,aux.2,pj]
  exact ⟨rfl,rfl⟩

/-- If the preserved subspace J leaves only one visible contrast, the trace
    actually reconstructs the *entire* defect, word by word. -/
theorem recover (P J : Mat I) (M : S → Mat I) (u v : I → ℂ)
    (hp : P*P=P) (e : P-J = vecMulVec u v)
    (pj : P * J = J) (jp : J * P = J)
    (mj : ∀ s, M s * J = J) (jm : ∀ s, J * M s = J) (w : List S) :
    late P M w - early P M w =
      (trace (late P M w) - trace (early P M w)) • (P-J) := by
  have l := stationary P J M pj jp mj jm w
  have r : J * early P M w = J ∧ early P M w * J = J :=
    stationary P J (fun s => P * M s * P) pj jp
      (fun s => by rw [mul_assoc _ P J,pj,mul_assoc,mj,pj])
      (fun s => by rw [← mul_assoc,← mul_assoc,jp,jm,jp]) w
  have left (X : Mat I) : P * (P * X * P) = P * X * P := by
    rw [← mul_assoc, ← mul_assoc,hp]
  have right (X : Mat I) : P * X * P * P = P * X * P := by
    rw [mul_assoc _ P P,hp]
  rw [← Matrix.trace_sub]
  apply one_contrast _ _ u v e
  · rw [sub_mul,mul_sub,mul_sub,l.1,r.1,sub_self,sub_zero]
    exact congrArg₂ (· - ·) (left _) (left _)
  · rw [mul_sub,sub_mul,sub_mul,l.2,r.2,sub_self,sub_zero]
    exact congrArg₂ (· - ·) (right _) (right _)

end
end HiddenReturns.Gates
