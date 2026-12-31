/-
SPDX-License-Identifier: Apache-2.0
If the full histogram is replaced by one quadratic moment, the sharp
constant depends on the number of rows and tends to 1/3 instead of 1/8.
-/
import Cube

open Finset
noncomputable section
namespace ProjectionEighth

variable {ι : Type*} [Fintype ι]

def energyA (a b : ι → ℝ) (t : ℝ) := ∑ i, ((a i)^2 + (b i+t)^2)
def energyB (a b : ι → ℝ) (t : ℝ) := ∑ i, ((a i+t)^2 + (b i)^2)

theorem energy_difference (a b : ι → ℝ) (t : ℝ) :
    energyB a b t - energyA a b t = 2*t*((∑ i, a i) - ∑ i, b i) := by
  unfold energyB energyA
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

def delta (a b t : ℝ) := max (a+t) b - max a (b+t)

theorem delta_bounds {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    delta a b t ≤ t ∧ delta a b t ≤ a := by
  have u := le_max_left a (b+t)
  have v := le_max_right a (b+t)
  unfold delta
  rcases max_choice (a+t) b with h|h <;> rw [h] <;> constructor <;> linarith

theorem force_exception {a b : ι → ℝ} {t : ℝ}
    (h : (∑ i, a i) = ∑ i, b i) (hd : 0 < ∑ i, delta (a i) (b i) t) :
    ∃ j, a j+t < b j := by
  by_contra! bad
  have r : (∑ i, delta (a i) (b i) t) ≤ ∑ i, (a i - b i) := by
    refine sum_le_sum (fun i _ => ?_)
    rw [delta, max_eq_left (bad i)]
    linarith only [le_max_right (a i) (b i+t)]
  rw [sum_sub_distrib,h,sub_self] at r
  exact not_le_of_gt hd r

theorem moment_direction {a b : ι → ℝ} {t : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (ht : 0 ≤ t) (hm : 2 ≤ (Fintype.card ι : ℝ))
    (h : (∑ i, a i) = ∑ i, b i) :
    (3 * (Fintype.card ι : ℝ) - 2) * (hitsB a b t - hitsA a b t) ≤
      (Fintype.card ι - (2:ℝ)) * mass a b t := by
  classical
  let d := fun i => delta (a i) (b i) t
  have diff : hitsB a b t - hitsA a b t = ∑ i, d i := by
    rw [hitsB,hitsA,← sum_sub_distrib]
    rfl
  rw [diff]
  rcases le_or_gt (∑ i, d i) 0 with h0|h0
  · have nn : 0 ≤ mass a b t := sum_nonneg fun i _ =>
      add_nonneg (add_nonneg (ha i) (hb i)) ht
    exact (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 3*(Fintype.card ι : ℝ)-2)
      h0).trans (mul_nonneg (sub_nonneg.mpr hm) nn)
  obtain ⟨j,hj⟩ := force_exception h h0
  have dj : d j = -t := by
    have r : a j ≤ b j+t := by linarith
    unfold d delta
    rw [max_eq_right hj.le, max_eq_right r]
    ring
  have u : (∑ i, d i) ≤ ∑ i, (t - if i = j then 2*t else 0) := by
    refine sum_le_sum (fun i _ => ?_)
    by_cases p : i = j
    · rw [p,dj,ite_eq_left rfl]
      linarith
    · rw [ite_eq_right p,sub_zero]
      exact (delta_bounds (ha i) (hb i) ht).1
  have v : (∑ i, d i) ≤ ∑ i, (a i - if i = j then t else 0) := by
    refine sum_le_sum (fun i _ => ?_)
    by_cases p : i = j
    · rw [p,dj,ite_eq_left rfl]
      linarith only [ha j]
    · rw [ite_eq_right p,sub_zero]
      exact (delta_bounds (ha i) (hb i) ht).2
  have hmass : mass a b t = 2*(∑ i, a i) + (Fintype.card ι:ℝ)*t := by
    rw [mass, sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← h]
    ring
  simp only [sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul] at u v
  rw [hmass]
  linarith only [mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ (Fintype.card ι:ℝ)+2),
    mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hm)]

/-- For m rows (m ≥ 2) the sharp fraction is (m-2)/(3m-2). -/
theorem moment_bound {a b : ι → ℝ} {t : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (ht : 0 ≤ t) (hm : 2 ≤ (Fintype.card ι : ℝ))
    (h : energyA a b t = energyB a b t) :
    (3 * (Fintype.card ι : ℝ) - 2) * |hitsA a b t - hitsB a b t| ≤
      (Fintype.card ι - (2:ℝ)) * mass a b t := by
  rcases ht.eq_or_lt with z|p
  · subst t
    have nn : 0 ≤ mass a b 0 := sum_nonneg fun i _ =>
      add_nonneg (add_nonneg (ha i) (hb i)) le_rfl
    simpa [hitsA,hitsB] using (mul_nonneg (sub_nonneg.mpr hm) nn)
  have e := energy_difference a b t
  rw [h, sub_self] at e
  have s := sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left
    (by positivity : 2*t ≠ 0))
  rcases le_total (hitsA a b t) (hitsB a b t) with h₀|h₀
  · rw [abs_of_nonpos (sub_nonpos.mpr h₀),neg_sub]
    exact moment_direction ha hb ht hm s
  · rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
    have u := moment_direction hb ha ht hm s.symm
    have h₁ : hitsA b a t = hitsB a b t := by simp [hitsA,hitsB,max_comm]
    have h₂ : hitsB b a t = hitsA a b t := by simp [hitsA,hitsB,max_comm]
    have h₃ : mass b a t = mass a b t := by simp [mass,add_comm]
    rwa [h₁,h₂,h₃] at u

/-- A single exceptional row is enough to attain the bound. -/
theorem moment_sharp (n : ℕ) :
    ∃ a b : Fin (n+2) → ℝ, (∀ i, 0 ≤ a i ∧ 0 ≤ b i) ∧
      energyA a b 1 = energyB a b 1 ∧
      hitsA a b 1 = 2*n+3 ∧ hitsB a b 1 = 3*n+3 ∧ mass a b 1 = 3*n+4 ∧
      (3 * ((n:ℝ)+2) - 2) * |hitsA a b 1 - hitsB a b 1| =
        ((n:ℝ)+2 - 2) * mass a b 1 := by
  let a : Fin (n+2) → ℝ := fun i => if i = 0 then 0 else 1
  let b : Fin (n+2) → ℝ := fun i => if i = 0 then n+1 else 0
  have hn : (0:ℝ) ≤ n := by positivity
  have e : (∑ i, a i) = ∑ i, b i := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [a,b,add_comm]
  have u : hitsA a b 1 = 2*n+3 := by
    rw [hitsA,Fin.sum_univ_succ]
    simp [a,b,max_eq_right (show (0:ℝ) ≤ n+1+1 by linarith)]
    ring
  have v : hitsB a b 1 = 3*n+3 := by
    rw [hitsB,Fin.sum_univ_succ]
    simp [a,b]
    ring
  have w : mass a b 1 = 3*n+4 := by
    rw [mass,Fin.sum_univ_succ]
    simp [a,b]
    ring
  refine ⟨a,b,?_,?_,u,v,w,?_⟩
  · intro i
    unfold a b
    split <;> constructor <;> positivity
  · have s := energy_difference a b 1
    rw [e, sub_self,mul_zero] at s
    exact (sub_eq_zero.mp s).symm
  · rw [u,v,w,abs_of_nonpos (by linarith : 2*(n:ℝ)+3-(3*n+3) ≤ 0)]
    ring

def energy (A : Table ι) := ∑ i, ((A i false)^2 + (A i true)^2)

theorem Aligned.energy_eq {A : Table ι} {x y : ι → ℝ} (h : Aligned A x y) :
    energy A = ∑ i, ((x i)^2 + (y i)^2) := by
  refine sum_congr rfl ?_
  intro i _
  rcases h i with ⟨u,v⟩|⟨u,v⟩ <;> simp only [u,v,add_comm]

theorem cube_moment_bound [DecidableEq ι] {A B : Table (ι → Bool)}
    (ha : ∀ x z, 0 ≤ A x z) (hb : ∀ x z, 0 ≤ B x z)
    (hf : SameFaces A B) (hc : energy A = energy B)
    (hm : 2 ≤ (Fintype.card (ι → Bool) : ℝ)) :
    (3 * (Fintype.card (ι → Bool) : ℝ) - 2) * |hits A - hits B| ≤
      (Fintype.card (ι → Bool) - (2:ℝ)) * total A := by
  obtain ⟨t,ht,hs⟩ := hf.shift
  obtain ⟨a,b,xa,xb,r,s⟩ := orient ha hb hf.1 hs
  rw [r.energy_eq,s.energy_eq] at hc
  rw [r.observables.2.1,s.observables.2.1,r.observables.2.2]
  simp only [← add_assoc]
  exact moment_bound xa xb ht hm hc

end ProjectionEighth
