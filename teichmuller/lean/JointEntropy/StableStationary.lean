import JointEntropy.StableDefs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! A positive reweighting that balances all directions at once.
The diagonal does not contribute to motion and can have either sign.
No stochastic normalization or simplicity of the nullspace is needed. -/

open Finset Matrix
namespace Teichmuller.Mix

variable {n : ℕ} {Q : Table n} {u : Point n}

/-- Any balanced reweighting annihilates every motion, even for a
signed candidate u obtained directly from linear algebra. -/
theorem stationary_motion_zero
    (h : ∀ i, (∑ j, u i * Q i j) = ∑ j, u j * Q j i) (v : Point n) :
    ∑ i, u i * motion Q v i = 0 := by
  calc
    _ = ∑ i, ∑ j, (u i*Q i j*v j - u i*Q i j*v i) := by
      unfold motion
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = 0 := by
      simp only [sum_sub_distrib]
      rw [sub_eq_zero, sum_comm]
      exact sum_congr rfl fun i _ => by rw [← sum_mul, ← sum_mul, h i]

/-- If one coordinate is positive, so are all the others. Test against
the indicator of the nonpositive coordinates. All crossing terms have
the same sign, and every edge out of the positive part is strictly paid. -/
private theorem positive_of_one
    (hq : ∀ i j, i ≠ j → 0 < Q i j)
    (h : ∀ i, (∑ j, u i * Q i j) = ∑ j, u j * Q j i)
    {k : Fin n} (hk : 0 < u k) : ∀ i, 0 < u i := by
  let v : Point n := fun i => if 0 < u i then 0 else 1
  have hn (i j : Fin n) : 0 ≤ u i * (Q i j * (v j - v i)) := by
    by_cases hij : i = j
    · simp [hij]
    have hp := hq i j hij
    unfold v
    by_cases hi : 0 < u i <;> by_cases hj : 0 < u j <;> simp [hi, hj]
    · exact hp.le
    · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hi) hp.le
  have hz := stationary_motion_zero h v
  simp only [motion, Finset.mul_sum] at hz
  have hrow := (sum_eq_zero_iff_of_nonneg
    (fun i _ => sum_nonneg fun j _ => hn i j)).mp hz k (mem_univ k)
  intro i
  by_contra hi
  have hki : k ≠ i := fun he => hi (he ▸ hk)
  have he := (sum_eq_zero_iff_of_nonneg (fun j _ => hn k j)).mp hrow i (mem_univ i)
  simp only [v, ite_eq_left hk, ite_eq_right hi, sub_zero, mul_one] at he
  exact (mul_pos hk (hq k i hki)).ne' he

/-- A constant vector lies in the right kernel, so the transpose also
has nontrivial kernel. The cut argument fixes its sign. -/
theorem stationary [NeZero n] (hq : ∀ i j, i ≠ j → 0 < Q i j) :
    ∃ u : Point n, (∀ i, 0 < u i) ∧ ∀ i, (∑ j, u i * Q i j) = ∑ j, u j * Q j i := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of Q - Matrix.diagonal (fun i => ∑ j, Q i j)
  have hM : M *ᵥ (1 : Point n) = 0 := by
    unfold M
    rw [Matrix.sub_mulVec]
    ext i
    rw [Pi.sub_apply, Matrix.mulVec_diagonal]
    simp [Matrix.mulVec_apply, dotProduct]
  have hdet : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨1, one_ne_zero, hM⟩
  obtain ⟨u, hu, he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hb (i : Fin n) : (∑ j, u i * Q i j) = ∑ j, u j * Q j i := by
    unfold M at he
    rw [Matrix.vecMul_sub, sub_eq_zero] at he
    have h := congrFun he i
    rw [Matrix.vecMul_diagonal, Matrix.vecMul_apply, dotProduct] at h
    rw [← Finset.mul_sum]
    exact h.symm
  have hne : ∃ k, u k ≠ 0 := by
    by_contra! hall
    exact hu (funext hall)
  obtain ⟨k, hk⟩ := hne
  rcases hk.lt_or_gt with h | h
  · have hb' (i : Fin n) : (∑ j, (-u) i * Q i j) = ∑ j, (-u) j * Q j i := by
      simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, hb i]
    exact ⟨-u, positive_of_one hq hb' (k := k) (neg_pos.mpr h), hb'⟩
  · exact ⟨u, positive_of_one hq hb h, hb⟩

end Teichmuller.Mix
