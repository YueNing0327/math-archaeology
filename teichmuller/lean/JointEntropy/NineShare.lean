import JointEntropy.NineBudgetDefs
import JointEntropy.Endpoint

/-!
Nine.md §2. We certify the stronger share comparison at the end of ten.md
for the full physical exponent window, not just at the contact width.
-/

open Set
namespace JointEntropy.Nine

variable {p : ℝ}

/-- At bases in (0,1], evaluate the lower bound at p = 321/50.
Clearing the denominator only requires integer powers. -/
private theorem share_floor {x y z : ℝ} (hp : p ∈ Icc (6:ℝ) 6.42)
    (hx : x ∈ Ioc (0:ℝ) 1) (hz : x ≤ z)
    (hpow : y^50 ≤ x^321) : y ≤ z^p := by
  calc
    y ≤ x^(6.42:ℝ) := by
      apply le_of_pow_le_pow_left₀ (by norm_num : (50:ℕ) ≠ 0) (Real.rpow_nonneg hx.1.le _)
      rw [← Real.rpow_mul_natCast hx.1.le, Nat.cast_ofNat,
        show (6.42:ℝ)*50 = (321:ℕ) by norm_num, Real.rpow_natCast]
      exact hpow
    _ ≤ x^p := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 hp.2
    _ ≤ z^p := Real.rpow_le_rpow hx.1.le hz (by linarith only [hp.1])

set_option exponentiation.threshold 512 in
/-- Keep the small negative term from the strengthened increment test.
The geometric knee A₀ is 12 log 2, distinct from 12.24. -/
theorem share_bound (hp : p ∈ Icc (6:ℝ) 6.42) :
    1 ≤ A₀ ∧ A₀+2 ≤ 12.24 ∧
    0.41766 < ((A₀+2)/12.24)^p + (A₀/12.24)^p - ((1:ℝ)/12.24)^p := by
  have hmin : 8.317766 ≤ A₀ := by unfold A₀; linarith only [Real.log_two_gt_d9]
  have hA : (0:ℝ) < 12.24 := by norm_num
  have hbig : 0.333935 ≤ ((A₀+2)/12.24)^p :=
    share_floor (x := 0.8429547) hp (by norm_num)
      ((le_div_iff₀ hA).mpr (by linarith only [hmin])) (by norm_num)
  have hsmall : 0.083730 ≤ (A₀/12.24)^p :=
    share_floor (x := 0.679556) hp (by norm_num)
      ((le_div_iff₀ hA).mpr (by linarith only [hmin])) (by norm_num)
  have hbase : ((1:ℝ)/12.24)^p ≤ 0.000001 :=
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp.1).trans (by norm_num)
  exact ⟨by linarith only [hmin], by unfold A₀; linarith only [Real.log_two_lt_d9],
    by linarith only [hbig, hsmall, hbase]⟩

theorem share_budget (hp : p ∈ Icc (6:ℝ) 6.42) :
    0.415*(12.24:ℝ)^p ≤ (A₀+2)^p + A₀^p - 1 := by
  obtain ⟨h, _, hf⟩ := share_bound hp
  have hzero := zero_le_one.trans h
  have hA : (0:ℝ) < 12.24 := by norm_num
  rw [Real.div_rpow (by positivity) hA.le, Real.div_rpow hzero hA.le,
    Real.div_rpow zero_le_one hA.le, Real.one_rpow] at hf
  rw [← le_div_iff₀ (Real.rpow_pos_of_pos hA p), sub_div, add_div]
  exact le_trans (by norm_num) hf.le

/-- The physical endpoint share α is paid only on the increment w(Av)-w(0).
This also covers zero height and a vanishing transverse power Y. -/
theorem endpoint_payment_full {Y l g v : ℝ} (hp : p ∈ Icc (6:ℝ) 6.42)
    (hY : 0 ≤ Y) (hv : 0 ≤ v) (hl : v ≤ l/2) (hg : A₀*v ≤ g) :
    let w := endpointWeight p 1 Y
    w (l-v)+0.415*w (12.24*v)+(1-0.415)*w 0 ≤ w (l+g)+w g :=
  JointEntropy.endpoint_payment (by linarith only [hp.1]) zero_le_one hY
    (share_bound hp).1 (by norm_num) (by norm_num) (share_budget hp) hv hl hg

theorem endpoint_payment {Y l g v : ℝ} (hp : p ∈ Icc (6.409:ℝ) 6.410)
    (hY : 0 ≤ Y) (hv : 0 ≤ v) (hl : v ≤ l/2) (hg : A₀*v ≤ g) :
    let w := endpointWeight p 1 Y
    w (l-v)+0.415*w (12.24*v)+(1-0.415)*w 0 ≤ w (l+g)+w g :=
  endpoint_payment_full ⟨by linarith only [hp.1], by linarith only [hp.2]⟩ hY hv hl hg

end JointEntropy.Nine
