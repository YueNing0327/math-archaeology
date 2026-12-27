import JointEntropy.CrossDefs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! high-scalar.md §1 and min-coordinate.md (2).
A rational anchor just above each critical point lets the supporting
line bound the entire interval. No optimizer or approximate root is used. -/
open Set
namespace JointEntropy.Cross

variable {p t x l c v : ℝ}

private theorem tangent_power (hp : 1 ≤ p) (ht : 0 < t) (hx : 0 ≤ x) :
    p*t^(p-1)*(x-t) ≤ x^p-t^p := by
  have h := one_add_mul_self_le_rpow_one_add (s := x/t-1)
    (by linarith only [div_nonneg hx ht.le]) hp
  rw [add_sub_cancel, Real.div_rpow hx ht.le, le_div_iff₀ (by positivity)] at h
  rw [le_sub_iff_add_le, Real.rpow_sub_one ht.ne']
  exact (le_of_eq (by field_simp; ring)).trans h

/-- For x before the zero of the tangent the bound is immediate.
Beyond it, replacing the slope by the smaller l preserves the bound. -/
private theorem tangent_cap (hp : 1 ≤ p) (ht : 0 < t) (hx : 0 ≤ x)
    (hl : 0 ≤ l) (hc : 0 ≤ c) (hs : l ≤ c*p*t^(p-1)) :
    l*x-c*x^p ≤ l*((1-1/p)*t) := by
  have hp' := zero_lt_one.trans_le hp
  have h : p*t^(p-1)*(x-(1-1/p)*t) ≤ x^p := by
    have he : p*t^(p-1)*(x-(1-1/p)*t) = p*t^(p-1)*(x-t)+t^p := by
      rw [Real.rpow_sub_one ht.ne']
      field_simp
      ring
    rw [he]
    exact (le_sub_iff_add_le.mp (tangent_power hp ht hx))
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', ← mul_sub]
  rcases le_total (x-(1-1/p)*t) 0 with h₀ | h₀
  · exact (mul_nonpos_of_nonneg_of_nonpos hl h₀).trans
      (mul_nonneg hc (Real.rpow_nonneg hx _))
  refine (mul_le_mul_of_nonneg_right hs h₀).trans ?_
  rw [mul_assoc c p, mul_assoc c]
  exact mul_le_mul_of_nonneg_left h hc

private theorem anchors (hl : l = 1 ∨ l = 0.83) :
    ∃ t : ℝ, 0 < t ∧ l/(P-1) ≤ t^(P-1) ∧
      (1-1/P)-l+l*((1-1/P)*t) ≤ cap l := by
  rcases hl with rfl|rfl
  · refine ⟨0.815, by norm_num, ?_, by norm_num [P,cap]⟩
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
      show (P-1)*10 = ((121:ℕ):ℝ) by norm_num [P], Real.rpow_natCast]
    norm_num [P]
  · refine ⟨0.802, by norm_num, ?_, by norm_num [P,cap]⟩
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
      show (P-1)*10 = ((121:ℕ):ℝ) by norm_num [P], Real.rpow_natCast]
    norm_num [P]

theorem omega_cap (hl : l = 1 ∨ l = 0.83) (hv : v ∈ Icc (0:ℝ) 1) :
    ω P v-l*v ≤ cap l := by
  obtain ⟨t,ht,hs,hc⟩ := anchors hl
  have he : l ≤ (1-1/P)*P*t^(P-1) := by
    rw [show (1-1/P)*P = P-1 by norm_num [P], mul_comm]
    exact (div_le_iff₀ (by norm_num [P] : 0 < P-1)).mp hs
  have h := tangent_cap (by norm_num [P] : 1 ≤ P) ht (sub_nonneg.mpr hv.2)
    (by rcases hl with rfl|rfl <;> norm_num) (by norm_num [P]) he
  unfold ω
  linarith only [h,hc]

theorem omega_inc (hl : l = 1 ∨ l = 0.83) :
    MonotoneOn (fun v => ω P v-l*v) (Icc (0:ℝ) (1/6)) := by
  intro a ha b hb hab
  have h₀ : 0 < 1-b := by linarith only [hb.2]
  have h₁ : 0 ≤ 1-a := by linarith only [ha.2]
  have hz : (5/6:ℝ)^(13:ℝ) ≤ (1-b)^(P-1) :=
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by norm_num [P] : P-1 ≤ 13)).trans
      (Real.rpow_le_rpow (by norm_num) (by linarith only [hb.2]) (by norm_num [P]))
  have hs : l ≤ (1-1/P)*P*(1-b)^(P-1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by norm_num [P]))
    rcases hl with rfl|rfl <;> norm_num [P]
  have hd := tangent_power (by norm_num [P] : 1 ≤ P) h₀ h₁
  simp only [ω]
  linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_left hd (by norm_num [P] : 0 ≤ 1-1/P)]

theorem omega_full (hv : v ∈ Icc (0:ℝ) 1) : (1-v)*ω P v ≤ 0.71 := by
  have ht : 1/(P+1) ≤ (0.82:ℝ)^P := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
      show P*10 = ((131:ℕ):ℝ) by norm_num [P], Real.rpow_natCast]
    norm_num [P]
  have hs : 1 ≤ 1*(P+1)*(0.82:ℝ)^(P+1-1) := by
    rw [one_mul, add_sub_cancel_right, mul_comm]
    exact (div_le_iff₀ (by norm_num [P] : 0 < P+1)).mp ht
  have h := tangent_cap (by norm_num [P] : 1 ≤ P+1) (by norm_num)
    (sub_nonneg.mpr hv.2) zero_le_one zero_le_one hs
  rw [Real.rpow_add_of_nonneg (sub_nonneg.mpr hv.2) (by norm_num [P] : 0 ≤ P)
    zero_le_one, Real.rpow_one] at h
  calc
    _ = (1-1/P)*(1*(1-v)-1*((1-v)^P*(1-v))) := by unfold ω; ring
    _ ≤ (1-1/P)*(1*((1-1/(P+1))*0.82)) :=
      mul_le_mul_of_nonneg_left h (by norm_num [P])
    _ ≤ 0.71 := by norm_num [P]

end JointEntropy.Cross
