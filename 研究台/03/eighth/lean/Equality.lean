/-
SPDX-License-Identifier: Apache-2.0
The extremizers, not just the extremal ratio. Interchange a and b to
reverse the sign of the difference.
-/
import Eighth

open Finset
noncomputable section
namespace ProjectionEighth

variable {ι : Type*} [Fintype ι]

theorem equality_step {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (h : 8 * (max (x+t) y - max x (y+t)) = x+y+t + potential t x - potential t y) :
    x = y+t ∨ (x = 0 ∧ y = 3*t) := by
  have m := le_max_left x (y+t)
  have n := le_max_right x (y+t)
  have u : potential t y ≤ 6*y := min_le_left _ _
  have v : potential t y ≤ 4*y+2*t := min_le_of_right_le (min_le_left _ _)
  have w : potential t y ≤ 2*y+6*t :=
    min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
  have z : potential t y ≤ 12*t :=
    min_le_of_right_le (min_le_of_right_le (min_le_right _ _))
  rcases le_total y (x+t) with hyx|hyx
  · rw [max_eq_left hyx] at h
    left
    have q : potential t x = 6*x ∨ potential t x = 4*x+2*t ∨
        potential t x = 2*x+6*t ∨ potential t x = 12*t := by
      unfold potential
      rcases min_choice (6*x) (min (4*x+2*t) (min (2*x+6*t) (12*t))) with h₁|h₁
      · exact .inl h₁
      right
      rw [h₁]
      rcases min_choice (4*x+2*t) (min (2*x+6*t) (12*t)) with h₂|h₂
      · exact .inl h₂
      rw [h₂]
      exact .inr (min_choice _ _)
    rcases q with q|q|q|q <;> linarith only [m,n,u,v,w,hy,h,q]
  · rw [max_eq_right hyx] at h
    have nonneg : 0 ≤ potential t x := by
      unfold potential
      simp only [le_min_iff]
      exact ⟨by positivity, by positivity, by positivity, by positivity⟩
    right
    constructor <;> linarith only [n,w,z,hx,nonneg,h]

def Step (x y t : ℝ) : Prop :=
  (x = t ∧ y = 0) ∨ (x = 2*t ∧ y = t) ∨ (x = 3*t ∧ y = 2*t) ∨ (x = 0 ∧ y = 3*t)

theorem equality_profile {a b : ι → ℝ} {t : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (ht : 0 < t)
    (e : Equiv.Perm ι) (he : ∀ i, a (e i) = b i)
    (h : 8 * (hitsB a b t - hitsA a b t) = mass a b t) :
    ∀ i, Step (a i) (b i) t := by
  have hp : (∑ i, potential t (a i)) = ∑ i, potential t (b i) := by
    simpa only [he] using (Equiv.sum_comp e (fun i => potential t (a i))).symm
  have eq : ∀ i, a i = b i+t ∨ (a i = 0 ∧ b i = 3*t) := by
    have u := (sum_eq_sum_iff_of_le (s := (univ : Finset ι))
      (fun i _ => pointwise (ha i) (hb i) ht.le)).mp
    intro i
    refine equality_step (ha i) (hb i) ht.le (u ?_ i (mem_univ i))
    rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, hp, add_sub_cancel_right]
    exact h
  have small (i : ι) : b i ≤ 3*t := by
    obtain ⟨j,_,hi⟩ := exists_max_image (univ : Finset ι) b ⟨i,mem_univ i⟩
    have u := hi (e.symm j) (mem_univ _)
    have v := he (e.symm j)
    rw [Equiv.apply_symm_apply] at v
    rcases eq j with p|⟨_,p⟩
    · linarith
    · exact (hi i (mem_univ _)).trans_eq p
  have descend (i : ι) : b i = b (e i)+t ∨ b i = 0 := by
    rcases eq (e i) with h₁|⟨h₁,_⟩
    · exact .inl ((he i).symm.trans h₁)
    · exact .inr ((he i).symm.trans h₁)
  intro i
  rcases eq i with r|r
  · have cap : a i ≤ 3*t := by
      have h₁ := he (e.symm i)
      rw [Equiv.apply_symm_apply] at h₁
      exact h₁.trans_le (small _)
    rcases descend i with u|u
    · rcases descend (e i) with v|v
      · exact .inr (.inr (.inl ⟨by linarith only [r,u,v,cap,hb (e (e i))],
          by linarith only [r,u,v,cap,hb (e (e i))]⟩))
      · exact .inr (.inl ⟨by linarith only [r,u,v], by linarith only [u,v]⟩)
    · exact .inl ⟨by linarith only [r,u],u⟩
  · exact .inr (.inr (.inr r))

def level (b : ι → ℝ) (z : ℝ) : ℕ := (univ.filter fun i => b i = z).card

theorem equal_levels {a b : ι → ℝ} {t : ℝ} (ht : 0 < t)
    (e : Equiv.Perm ι) (he : ∀ i, a (e i) = b i)
    (p : ∀ i, Step (a i) (b i) t) :
    level b 0 = level b t ∧ level b t = level b (2*t) ∧
    level b (2*t) = level b (3*t) ∧ Fintype.card ι = 4 * level b 0 := by
  have tr (x y : ℝ) (q : ∀ i, a i = y ↔ b i = x) : level b x = level b y := by
    have r : level b x = level a y := by
      unfold level
      congr 1
      ext i
      simp [q]
    rw [r]
    have w := Equiv.sum_comp e (fun i => if a i = y then (1:ℕ) else 0)
    simpa [he,level] using w.symm
  have c₁ : level b 0 = level b t := by
    refine tr 0 t ?_
    intro i
    rcases p i with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩ <;>
      constructor <;> intro l <;> linarith only [h,k,l,ht]
  have c₂ : level b t = level b (2*t) := by
    refine tr t (2*t) ?_
    intro i
    rcases p i with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩ <;>
      constructor <;> intro l <;> linarith only [h,k,l,ht]
  have c₃ : level b (2*t) = level b (3*t) := by
    refine tr (2*t) (3*t) ?_
    intro i
    rcases p i with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩ <;>
      constructor <;> intro l <;> linarith only [h,k,l,ht]
  refine ⟨c₁,c₂,c₃,?_⟩
  let I (x : ℝ) (i : ι) := if b i = x then (1:ℕ) else 0
  have count (i : ι) : I 0 i + I t i + I (2*t) i + I (3*t) i = 1 := by
    unfold I
    rcases p i with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;>
      split_ifs <;> first | rfl | contradiction | linarith
  have u := sum_congr (s₁ := univ) rfl (fun i _ => count i)
  have q : level b 0 + level b t + level b (2*t) + level b (3*t) = Fintype.card ι := by
    simpa [level,I,sum_add_distrib] using u
  omega

theorem profile_sum {a b : ι → ℝ} {t : ℝ} (ht : 0 < t)
    (e : Equiv.Perm ι) (he : ∀ i, a (e i) = b i)
    (p : ∀ i, Step (a i) (b i) t) (f : ℝ → ℝ → ℝ) :
    (∑ i, f (a i) (b i)) = (level b 0 : ℝ) *
      (f t 0 + f (2*t) t + f (3*t) (2*t) + f 0 (3*t)) := by
  obtain ⟨c₁,c₂,c₃,_⟩ := equal_levels ht e he p
  have ne₁ : t ≠ 2*t := by linarith
  have ne₂ : t ≠ 3*t := by linarith
  have ne₃ : 2*t ≠ 3*t := by linarith
  have ne₄ : 0 ≠ 2*t := by linarith
  have ne₅ : 0 ≠ 3*t := by linarith
  have q (i : ι) : f (a i) (b i) =
       (if b i = 0 then f t 0 else 0) + (if b i = t then f (2*t) t else 0) +
       (if b i = 2*t then f (3*t) (2*t) else 0) + (if b i = 3*t then f 0 (3*t) else 0) := by
    rcases p i with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩ <;>
      simp [h,k,ht.ne,ht.ne',ne₁,ne₂,ne₃,ne₄,ne₅,ne₁.symm,ne₂.symm,ne₃.symm,ne₄.symm,ne₅.symm]
  have term (x y : ℝ) :
      (∑ i, if b i = x then y else 0) = (level b x : ℝ)*y := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, level]
  simp only [q, sum_add_distrib, term, ← c₃, ← c₂, ← c₁]
  ring

theorem profile_values {a b : ι → ℝ} {t : ℝ} (ht : 0 < t)
    (e : Equiv.Perm ι) (he : ∀ i, a (e i) = b i)
    (p : ∀ i, Step (a i) (b i) t) :
    hitsA a b t = 10 * level b 0 * t ∧ hitsB a b t = 12 * level b 0 * t ∧
    mass a b t = 16 * level b 0 * t := by
  have u := profile_sum ht e he p (fun x y => max x (y+t))
  have v := profile_sum ht e he p (fun x y => max (x+t) y)
  have w := profile_sum ht e he p (fun x y => x+y+t)
  refine ⟨u.trans ?_,v.trans ?_,w.trans ?_⟩
  · rw [zero_add,max_self,max_eq_left (by linarith : t+t ≤ 2*t),
        max_eq_left (by linarith : 2*t+t ≤ 3*t),max_eq_right (by linarith : 0 ≤ 3*t+t)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ t+t),max_eq_left (by linarith : t ≤ 2*t+t),
        max_eq_left (by linarith : 2*t ≤ 3*t+t), max_eq_right (by linarith : 0+t ≤ 3*t)]
    ring
  · ring

theorem equality_iff {a b : ι → ℝ} {t : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (ht : 0 < t)
    (e : Equiv.Perm ι) (he : ∀ i, a (e i) = b i) :
    8 * (hitsB a b t - hitsA a b t) = mass a b t ↔ ∀ i, Step (a i) (b i) t := by
  refine ⟨equality_profile ha hb ht e he,fun p => ?_⟩
  obtain ⟨u,v,w⟩ := profile_values ht e he p
  rw [u,v,w]
  ring

end ProjectionEighth
