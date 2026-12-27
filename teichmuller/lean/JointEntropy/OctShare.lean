import JointEntropy.OctBudgetDefs
import JointEntropy.Endpoint

/-!
eight.md §2. We certify the stronger share comparison at the end of ten.md
for the full physical exponent window, not just at the contact width.
-/

open Set
namespace JointEntropy.Oct

variable {p : ℝ}

/-- At bases in (0,1], evaluate the lower bound at p = 67/10.
Clearing the denominator only requires integer powers. -/
private theorem share_floor {x y z : ℝ} (hp : p ∈ Icc (6:ℝ) 6.70)
    (hx : x ∈ Ioc (0:ℝ) 1) (hz : x ≤ z)
    (hpow : y^10 ≤ x^67) : y ≤ z^p := by
  calc
    y ≤ x^(6.70:ℝ) := by
      apply le_of_pow_le_pow_left₀ (by norm_num : (10:ℕ) ≠ 0) (Real.rpow_nonneg hx.1.le _)
      rw [← Real.rpow_mul_natCast hx.1.le, Nat.cast_ofNat,
        show (6.70:ℝ)*10 = (67:ℕ) by norm_num, Real.rpow_natCast]
      exact hpow
    _ ≤ x^p := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 hp.2
    _ ≤ z^p := Real.rpow_le_rpow hx.1.le hz (by linarith only [hp.1])

set_option exponentiation.threshold 512 in
/-- Keep the small negative term from the strengthened increment test.
The geometric knee A₀ is 12 log 2, distinct from 11.63. -/
theorem share_bound (hp : p ∈ Icc (6:ℝ) 6.70) :
    1 ≤ A₀ ∧ A₀+2 ≤ 11.63 ∧
    0.554 < ((A₀+2)/11.63)^p + (A₀/11.63)^p - ((1:ℝ)/11.63)^p := by
  have hmin : 8.317766 ≤ A₀ := by unfold A₀; linarith only [Real.log_two_gt_d9]
  have hA : (0:ℝ) < 11.63 := by norm_num
  have hbig : 0.4483 ≤ ((A₀+2)/11.63)^p :=
    share_floor (x := 0.88716) hp (by norm_num)
      ((le_div_iff₀ hA).mpr (by linarith only [hmin])) (by norm_num)
  have hsmall : 0.1058 ≤ (A₀/11.63)^p :=
    share_floor (x := 0.71519) hp (by norm_num)
      ((le_div_iff₀ hA).mpr (by linarith only [hmin])) (by norm_num)
  have hbase : ((1:ℝ)/11.63)^p ≤ 0.000001 :=
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp.1).trans (by norm_num)
  exact ⟨by linarith only [hmin], by unfold A₀; linarith only [Real.log_two_lt_d9],
    by linarith only [hbig, hsmall, hbase]⟩

theorem share_budget (hp : p ∈ Icc (6:ℝ) 6.70) :
    0.55*(11.63:ℝ)^p ≤ (A₀+2)^p + A₀^p - 1 := by
  obtain ⟨h, _, hf⟩ := share_bound hp
  have hzero := zero_le_one.trans h
  have hA : (0:ℝ) < 11.63 := by norm_num
  rw [Real.div_rpow (by positivity) hA.le, Real.div_rpow hzero hA.le,
    Real.div_rpow zero_le_one hA.le, Real.one_rpow] at hf
  rw [← le_div_iff₀ (Real.rpow_pos_of_pos hA p), sub_div, add_div]
  exact le_trans (by norm_num) hf.le

/-- The physical endpoint share α is paid only on the increment w(Av)-w(0).
This also covers zero height and a vanishing transverse power Y. -/
theorem endpoint_payment_full {Y l g v : ℝ} (hp : p ∈ Icc (6:ℝ) 6.70)
    (hY : 0 ≤ Y) (hv : 0 ≤ v) (hl : v ≤ l/2) (hg : A₀*v ≤ g) :
    let w := endpointWeight p 1 Y
    w (l-v)+0.55*w (11.63*v)+(1-0.55)*w 0 ≤ w (l+g)+w g :=
  JointEntropy.endpoint_payment (by linarith only [hp.1]) zero_le_one hY
    (share_bound hp).1 (by norm_num) (by norm_num) (share_budget hp) hv hl hg

theorem endpoint_payment {Y l g v : ℝ} (hp : p ∈ Icc (6.696:ℝ) 6.697)
    (hY : 0 ≤ Y) (hv : 0 ≤ v) (hl : v ≤ l/2) (hg : A₀*v ≤ g) :
    let w := endpointWeight p 1 Y
    w (l-v)+0.55*w (11.63*v)+(1-0.55)*w 0 ≤ w (l+g)+w g :=
  endpoint_payment_full ⟨by linarith only [hp.1], by linarith only [hp.2]⟩ hY hv hl hg

end JointEntropy.Oct


