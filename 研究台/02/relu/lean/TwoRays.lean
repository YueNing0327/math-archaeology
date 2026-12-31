/-
SPDX-License-Identifier: Apache-2.0
A two-ray certificate for the uniform error on a box of a specified radius.
The scale and radius are separate homogeneous coordinates.
-/
import Cone

noncomputable section
namespace Homogeneous
open Finset
variable {n p q m : ℕ}

/-- Finite alternative: a nonnegative balanced sum is controlled by the
    individual zero terms and pairs of opposite signs. No inversion of a
    matrix or strict feasibility hypotheses. -/
lemma balanced_le (d g t : Vec m) (ht : ∀ i, 0 ≤ t i)
    (hz : ∀ i, d i = 0 → g i ≤ 0)
    (hc : ∀ i j, d j < 0 → 0 < d i → d i * g j - d j * g i ≤ 0)
    (balance : (∑ i, t i * d i) = 0) :
    (∑ i, t i * g i) ≤ 0 := by
  classical
  have finish (μ : ℝ) (h : ∀ i, g i ≤ μ * d i) : (∑ i, t i * g i) ≤ 0 := by
    have H : (∑ i, t i * g i) ≤ μ * ∑ i, t i * d i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm μ]
      exact mul_le_mul_of_nonneg_left (h i) (ht i)
    rwa [balance,mul_zero] at H
  let P := Finset.univ.filter fun i => 0 < d i
  let N := Finset.univ.filter fun i => d i < 0
  by_cases hp : P.Nonempty
  · obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image P (fun i => g i / d i) hp
    have hdu := (Finset.mem_filter.mp hu).2
    apply finish (g u/d u)
    intro i
    rcases lt_trichotomy (d i) 0 with hi|hi|hi
    · rw [div_mul_eq_mul_div,le_div_iff₀ hdu]
      linarith [hc u i hi hdu]
    · rw [hi,mul_zero]
      exact hz i hi
    · exact (div_le_iff₀ hi).mp (hmax i (mem_filter.mpr ⟨mem_univ i,hi⟩))
  have hnp (i : Fin m) : d i ≤ 0 :=
    le_of_not_gt fun hi => hp ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  by_cases hn : N.Nonempty
  · obtain ⟨u,_,hmin⟩ := Finset.exists_min_image N (fun i => g i/d i) hn
    apply finish (g u/d u)
    intro i
    rcases lt_or_eq_of_le (hnp i) with hi|hi
    · exact (le_div_iff_of_neg hi).mp (hmin i (mem_filter.mpr ⟨mem_univ _,hi⟩))
    · rw [hi,mul_zero]
      exact hz i hi
  exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (ht i)
    (hz i (le_antisymm (hnp i) (le_of_not_gt fun hi => hn ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)))

/-- The ray height is z, the ray residual is w, and d = radius - R * z.
    In the intended use, every ray has nonnegative height and radius, not
    simultaneously zero. Clearing denominators avoids any side conditions. -/
structure PairTest (d z w : Vec m) (E : ℝ) : Prop where
  at_radius : ∀ i, d i = 0 → |w i| ≤ E * z i
  crossing : ∀ i j, d j < 0 → 0 < d i →
    |d i * w j - d j * w i| ≤ E * (d i * z j - d j * z i)

lemma PairTest.bound {d z w : Vec m} {E : ℝ} (h : PairTest d z w E)
    (t : Vec m) (ht : ∀ i, 0 ≤ t i) (balance : (∑ i, t i*d i) = 0) :
    |∑ i, t i * w i| ≤ E * ∑ i, t i * z i := by
  have H (σ : ℝ) (hs : σ = 1 ∨ σ = -1) :
      σ * ∑ i, t i * w i ≤ E * ∑ i, t i * z i := by
    have B := balanced_le d (fun i => σ*w i-E*z i) t ht
    have hz : ∀ i, d i = 0 → σ*w i-E*z i ≤ 0 := by
      intro i hi
      rcases hs with e|e <;> rw [e] <;> linarith [(abs_le.mp (h.at_radius i hi)).1,
        (abs_le.mp (h.at_radius i hi)).2]
    have hc : ∀ i j, d j < 0 → 0 < d i →
        d i * (σ*w j-E*z j) - d j * (σ*w i-E*z i) ≤ 0 := by
      intro i j hj hi
      have c := abs_le.mp (h.crossing i j hj hi)
      rcases hs with e|e <;> rw [e] <;> linarith [c.1,c.2]
    have a := B hz hc balance
    have id : σ * ∑ i, t i * w i - E * ∑ i, t i * z i =
        ∑ i, t i * (σ*w i-E*z i) := by
      rw [mul_sum,mul_sum,←sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    exact sub_nonpos.mp (id.symm ▸ a)
  exact abs_le.mpr ⟨by linarith [H (-1) (Or.inr rfl)],by linarith [H 1 (Or.inl rfl)]⟩

structure Supports (f : Net n p q) (R E : ℝ) (x : Vec n) : Prop where
  finite : ∃ (m : ℕ) (r : Fin m → Vec (n+1)) (ρ t : Vec m) (j : Fin n),
    Cell f r j ∧ (∀ i, 0 ≤ t i) ∧ (∑ i, t i • r i) = Fin.cons 1 x ∧
    (∑ i, t i * ρ i) = R ∧
    PairTest (fun i => ρ i - R * r i 0) (fun i => r i 0)
       (fun i => f.lift (r i) - tail (r i) j) E

theorem Supports.sound {f : Net n p q} {R E : ℝ} {x : Vec n} (h : Supports f R E x)
    (u : Fin n) (hu : Wins x u) : |f.run x-x u| ≤ E := by
  obtain ⟨m,r,ρ,t,j,c,ht,s,rs,test⟩ := h.finite
  have scale : (∑ i, t i * r i 0) = 1 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fin.cons_zero] using
      congrArg (fun v : Vec (n+1) => v 0) s
  have balance : (∑ i, t i * (ρ i-R*r i 0)) = 0 := by
    have eq : ∑ i, t i * (ρ i-R*r i 0) =
        (∑ i, t i * ρ i) - R * ∑ i, t i * r i 0 := by
      rw [mul_sum,←sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [eq,rs,scale,mul_one,sub_self]
  have a := test.bound t ht balance
  have wins := c.best_sum t ht
  have y : tail (Fin.cons 1 x) = x := by funext i; simp [tail]
  rw [s,y] at wins
  have e : f.run x-x u = ∑ i, t i * (f.lift (r i) - tail (r i) j) := by
    rw [← lift_slice,← le_antisymm (hu j) (wins u)]
    have b : x j = tail (∑ i, t i • r i) j := by rw [s,y]
    rw [b,← s,c.lift_sum t ht]
    simp only [tail,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  simpa only [scale,mul_one] using a

theorem box_test (f : Net n p q) (R E : ℝ)
    (h : ∀ x, (∀ i, |x i| ≤ R) → Supports f R E x) :
    ∀ x, (∀ i, |x i| ≤ R) → ∀ i, Wins x i → |f.run x - x i| ≤ E :=
  fun x hx _ hi => (h x hx).sound _ hi

/-- Transfer a single, finite validation scale to a zero-bias conclusion when a
    certified quantization gap is available. -/
theorem finite_ray (f : Net n p q) (x : Vec n) (i : Fin n) {δ T E : ℝ}
    (ht : 0 < T) (big : E + f.cost < T * δ)
    (gap : f.main x ≠ x i → δ ≤ |f.main x-x i|)
    (probe : |f.run (T • x) - T*x i| ≤ E) : f.main x = x i := by
  by_contra ne
  linarith [(abs_le.mp (sandwich f x (x i) ht.le)).1,
    mul_le_mul_of_nonneg_left (gap ne) ht.le]

end Homogeneous
