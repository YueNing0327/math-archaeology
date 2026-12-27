import JointEntropy.Core

/-! Interpolation with separate prices for the two directed differences. -/
noncomputable section
namespace JointEntropy
open Set

/-- seven-next §2 (2), with K = C h₂. -/
theorem column_weighted {b u g L J P K : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1)
    (hL : 0 ≤ L) (hJ : J ≤ -2*L*Real.log b) (hP : P ≤ L*(1-b))
    (hK : K ≤ L-P) (hP0 : 0 ≤ P) :
    b*((1-g)*u*J/2 + g*(1-u)*P + K*H u) ≤ L*H ((1-b)*g+b*u) := by
  have h0 : b*(u*J/2 + K*H u) ≤ L*H (b*u) := by
    rw [H_mul]
    have hj : b*(u*J/2) ≤ L*(u*H b) := by
      unfold H Real.negMulLog
      linarith only [mul_le_mul_of_nonneg_left hJ (mul_nonneg hb.1 hu.1)]
    have hk := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (show K ≤ L by linarith) (H_nonneg hu)) hb.1
    linarith only [hj, hk]
  have h1 : b*((1-u)*P + K*H u) ≤ L*H (1-b+b*u) := by
    have hd := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hP (sub_nonneg.mpr (H_le hu.1))) hb.1
    have hk := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK (H_nonneg hu)) hb.1
    linarith only [hd, hk, mul_le_mul_of_nonneg_left (H_core hb hu) hL]
  have hbu := mul_nonneg hb.1 hu.1
  have ht := H_concave.2 (mem_Ici.mpr hbu)
    (mem_Ici.mpr (add_nonneg (sub_nonneg.mpr hb.2) hbu))
    (sub_nonneg.mpr hg.2) hg.1 (sub_add_cancel 1 g)
  simp only [smul_eq_mul] at ht
  rw [show (1-g)*(b*u)+g*(1-b+b*u) = (1-b)*g+b*u by ring] at ht
  linarith only [mul_le_mul_of_nonneg_left ht hL,
    mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hg.2), mul_le_mul_of_nonneg_left h1 hg.1]

/-- The family of allocations in eight §1 (2), in product rather than reciprocal form. -/
theorem column {b u g ρ t : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1)
    (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (htb : t ≤ -2*Real.log b) (htρ : ρ*t ≤ 1-b) :
    (1-g)*u*b*t/2 + g*(1-u)*ρ*b*t + (1-ρ*t)*b*H u ≤ H ((1-b)*g+b*u) := by
  have hc := column_weighted (J := t) (P := ρ*t) (K := 1-ρ*t) hb hu hg
    zero_le_one (by simpa using htb) (by simpa using htρ) le_rfl (mul_nonneg hρ ht)
  linarith only [hc]

end JointEntropy
