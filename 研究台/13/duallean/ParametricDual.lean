/-
SPDX-License-Identifier: Apache-2.0
Clock derivatives and the reciprocal parametrization. The derivative of the
optimized value is squeezed between an affine support and a fixed intercept.
-/
import TiltGeometry

open MeasureTheory Filter RankRead RankRead.Law
open scoped Topology
noncomputable section
namespace DualClock

theorem sandwich_derivative {a b c : ℝ → ℝ} {x d : ℝ}
    (ha : HasDerivAt a d x) (hc : HasDerivAt c d x)
    (hab : ∀ t, a t ≤ b t) (hbc : ∀ t, b t ≤ c t) (he : a x = c x) :
    HasDerivAt b d x := by
  have hbe : b x = a x := le_antisymm ((hbc x).trans he.ge) (hab x)
  have hdiff : HasDerivAt (fun t => c t - a t) 0 x := by
    simpa only [sub_self] using hc.fun_sub ha
  have hmid : HasDerivAt (fun t => b t - a t) 0 x := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hdiff ⊢
    refine squeeze_zero_norm ?_ (tendsto_zero_iff_norm_tendsto_zero.mp hdiff)
    intro t
    simp only [hbe,← he,sub_self,sub_zero,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hab _)),
      abs_of_nonneg (sub_nonneg.mpr ((hab _).trans (hbc _)))]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (hbc _) le_rfl) (abs_nonneg _)
  simpa only [sub_add_cancel,zero_add] using hmid.fun_add ha

variable {n : ℕ} [NeZero n] (p : Law (Fin n))

theorem Fp_derivative {s : ℝ} {z : Fin n → ℝ} (hz : centered p s z = Fp p s) :
    HasDerivAt (Fp p) (tiltMean z s) s := by
  have ha : HasDerivAt (fun u => Fp p s + (u-s)*tiltMean z s) (tiltMean z s) s := by
    simpa only [one_mul] using (((hasDerivAt_id' s).sub_const s).mul_const
      (tiltMean z s)).const_add (Fp p s)
  have hc : HasDerivAt (fun u => centered p u z) (tiltMean z s) s :=
    ((ceiling_deriv z s).sub_const (p.E z)).sub_const p.H
  exact sandwich_derivative ha hc (slope_bound p hz) (fun u => Fp_le p u z)
    (by rw [sub_self,zero_mul,add_zero,hz])

theorem derivative_strict (hp : ∀ i, 0 < p.mass i) (hH : 0 < p.H) :
    StrictMonoOn (deriv (Fp p)) (Set.Ici 0) := by
  intro s hs u hu hsu
  obtain ⟨z,hz⟩ := intercept p hp hs
  obtain ⟨y,hy⟩ := intercept p hp hu
  have h := strict_slope p hp hH hz hu hsu.ne
  have h' := slope_bound p hy s
  rw [(Fp_derivative p hz).deriv,(Fp_derivative p hy).deriv]
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hsu)).mp
  linarith only [h,h']

theorem contact (hp : ∀ i, 0 < p.mass i) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ p.H)
    {s : ℝ} {z : Fin n → ℝ} (he : ceiling z s - p.E z - s*d = frontier p d) :
    centered p s z = Fp p s ∧ HasDerivAt (Fp p) d s ∧ Jp p d = s*d - Fp p s := by
  have hz : centered p s z = Fp p s := by
    refine le_antisymm ?_ (Fp_le _ _ _)
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨y,rfl⟩
    unfold centered
    linarith only [he,frontier_le p hd hu y s]
  have hm : tiltMean z s = d := by
    simpa only [tiltMean,logits_one,E,Pi.zero_apply,mul_zero,Finset.sum_const_zero,
      zero_add,one_mul] using balance hd hu he 0 1
  refine ⟨hz,hm ▸ Fp_derivative p hz,?_⟩
  rw [saving_identity p hp hd hu,← hz,centered]
  linarith only [he]

theorem inverse_contact (hp : ∀ i, 0 < p.mass i) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ p.H)
    {s : ℝ} {z : Fin n → ℝ} (hs : 0 < s)
    (he : ceiling z s - p.E z - s*d = frontier p d) :
    ceiling (fun i => z i/s) s⁻¹ - p.E (fun i => z i/s) - s⁻¹*frontier p d =
      frontier p (frontier p d) := by
  have h : s * p.E (fun i => z i/s) = p.E z := by
    rw [← E_mul]
    exact p.E_congr fun i => mul_div_cancel₀ _ hs.ne'
  rw [frontier_involution p hp hd hu]
  apply mul_left_cancel₀ hs.ne'
  rw [mul_sub,mul_sub,h,← mul_assoc s s⁻¹,mul_inv_cancel₀ hs.ne',one_mul,← reciprocal _ hs]
  linarith only [he]

/-- Equations (5) and (7) at every interior budget. The slope is unique
among all positive real parameters; the premise is the budget, not a solution. -/
theorem parametric (hp : ∀ i, 0 < p.mass i) {d : ℝ} (hd : 0 < d) (hu : d < p.H) :
    ∃ s : ℝ, 0 < s ∧ HasDerivAt (Fp p) d s ∧
      HasDerivAt (Fp p) (frontier p d) s⁻¹ ∧
      Jp p d = s*d - Fp p s ∧ Jp p d = p.H - deriv (Fp p) s⁻¹ ∧
      (∀ u, 0 < u → deriv (Fp p) u = d → u = s) := by
  obtain ⟨z,s,hs,he⟩ := interior_contact p hp hd hu
  obtain ⟨_,h₁,h₂⟩ := contact p hp hd.le hu.le he
  obtain ⟨_,h₃,_⟩ := contact p hp (frontier_nonneg p hd.le hu.le)
    (frontier_cap p hp hd.le hu.le) (inverse_contact p hp hd.le hu.le hs he)
  refine ⟨s,hs,h₁,h₃,h₂,?_,?_⟩
  · rw [h₃.deriv,saving_identity p hp hd.le hu.le]
  · intro u hu' he'
    exact (derivative_strict p hp (hd.trans hu)).injOn hu'.le hs.le (he'.trans h₁.deriv.symm)

end DualClock
