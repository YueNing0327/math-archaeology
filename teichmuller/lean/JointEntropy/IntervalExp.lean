import JointEntropy.IntervalExpDefs
import JointEntropy.IntervalOps

/-! Soundness of the signed fixed-point exponential and the verified
logarithm / power enclosures. No accuracy assumption on a log guess.
A failing check invalidates the result instead of certifying a bound. -/
namespace JointEntropy.Cert

private theorem v_nat_nonneg (x : ℕ) : 0 ≤ v x :=
  div_nonneg (by exact_mod_cast Nat.zero_le x) S_pos.le

private theorem square_round_down (x : ℕ) :
    v ((x^2 / S.toNat : ℕ) : ℤ) ≤ (v x)^2 := by
  have h : ((x^2 / S.toNat : ℕ) : ℝ) * (S : ℝ) ≤ (x:ℝ)^2 := by
    have h' := (Nat.cast_le (α := ℝ)).mpr (Nat.div_mul_le_self (x^2) S.toNat)
    rw [Nat.cast_mul, ← Int.cast_natCast S.toNat, Int.toNat_of_nonneg scale_pos.le,
      Nat.cast_pow] at h'
    exact h'
  unfold v
  rw [Int.cast_natCast, Int.cast_natCast, div_pow, div_le_div_iff₀ S_pos (sq_pos_of_pos S_pos)]
  simpa only [sq, mul_assoc] using mul_le_mul_of_nonneg_right h S_pos.le

/-- This estimate includes the round-down loss at *each* squaring. -/
theorem sqDown_le (x n : ℕ) : v (sqDown x n) ≤ (v x)^(2^n : ℕ) := by
  induction n with
  | zero => simp [sqDown]
  | succ n ih =>
    rw [sqDown, pow_succ (2:ℕ) n, pow_mul]
    exact (square_round_down _).trans (pow_le_pow_left₀ (v_nat_nonneg _) ih 2)

/-- Start from 1+u ≤ exp u at u = v(x)/2⁶⁶. If the rounded value
is negative, replacing it by zero is still a lower bound. -/
private theorem exp_seed_le (x : ℤ) :
    v ((S + x / (2^66)).toNat : ℤ) ≤ Real.exp (v x / 2^66) := by
  rcases le_total 0 (S + x / (2^66)) with h | h
  · rw [Int.toNat_of_nonneg h]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have hfloor := floor_le x (by positivity : (0:ℤ) < 2^66)
    rw [Int.cast_pow, Int.cast_ofNat] at hfloor
    unfold v
    rw [Int.cast_add, add_div, div_self S_pos.ne', add_comm, div_right_comm (x:ℝ)]
    exact add_le_add_left (div_le_div_of_nonneg_right hfloor S_pos.le) _
  · rw [Int.toNat_of_nonpos h]
    simpa [v] using (Real.exp_pos (v x / 2^66)).le

theorem lowerExp_le (x : ℤ) : v (lowerExp x) ≤ Real.exp (v x) := by
  let z := (S + x / (2^66)).toNat
  refine (sqDown_le z 66).trans ?_
  refine (pow_le_pow_left₀ (v_nat_nonneg z) (exp_seed_le x) (2^66 : ℕ)).trans_eq ?_
  rw [← Real.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]

private theorem neg_lowerExp_le (x : ℤ) : v (lowerExp (-x)) ≤ (Real.exp (v x))⁻¹ := by
  have he : v (-x) = -v x := by rw [v, v, Int.cast_neg, neg_div]
  simpa only [he, Real.exp_neg] using lowerExp_le (-x)

private theorem ceil_reciprocal {y : ℤ} (hy : 0 < y) :
    (v y)⁻¹ ≤ v (-(-(S^2)/y)) := by
  have h := le_ceil (S^2) hy
  rw [Int.cast_pow] at h
  unfold v
  rw [inv_div, le_div_iff₀ S_pos, div_mul_eq_mul_div, ← sq]
  exact h

variable {a b : I} {x y : ℝ}

theorem I.Holds.exp (hx : a.Holds x) : a.exp.Holds (Real.exp x) := by
  intro hok
  simp only [I.exp, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hl, hu⟩ := hx hok.1
  refine ⟨(lowerExp_le _).trans (Real.exp_monotone hl), ?_⟩
  have hp : 0 < v (lowerExp (-a.hi)) := div_pos (Int.cast_pos.mpr hok.2) S_pos
  refine (Real.exp_monotone hu).trans (le_trans ?_ (ceil_reciprocal hok.2))
  exact (le_inv_comm₀ (Real.exp_pos _) hp).mpr (neg_lowerExp_le _)

/-- Verify the lower endpoint without taking a rounded reciprocal. -/
private theorem log_lower {m k : ℤ} (hm : 0 < m) (hk : S^2 ≤ m * lowerExp (-k)) :
    Real.exp (v k) ≤ v m := by
  have hp := div_pos (Int.cast_pos.mpr hm) S_pos
  have hmul : 1 ≤ v m * v (lowerExp (-k)) := by
    unfold v
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos S_pos S_pos), one_mul, ← sq,
      ← Int.cast_pow, ← Int.cast_mul, Int.cast_le]
    exact hk
  have h := hmul.trans (mul_le_mul_of_nonneg_left (neg_lowerExp_le k) hp.le)
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at h
  exact h

theorem I.Holds.log (hx : a.Holds x) (h : I) : (a.log h).Holds (Real.log x) := by
  intro hok
  simp only [I.log, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hpos := hx.pos hok.1.1
  have ha := hok.1.1
  simp only [I.pos, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨hl, hu⟩ := hx ha.1
  constructor
  · exact (Real.le_log_iff_exp_le hpos).mpr ((log_lower ha.2 hok.1.2).trans hl)
  · exact (Real.log_le_iff_le_exp hpos).mpr (hu.trans ((v_mono hok.2).trans (lowerExp_le _)))

/-- Real powers use exp(log x · y); successful output implies that
the complete base interval is strictly positive. -/
theorem I.Holds.pow (hx : a.Holds x) (hy : b.Holds y) (h : I) :
    (a.pow b h).Holds (x^y) := by
  intro hok
  have hmul : ((a.log h)*b).ok = true := by
    simp only [I.pow, I.exp, Bool.and_eq_true] at hok
    exact hok.1
  have hlog := (Bool.and_eq_true _ _).mp (show (a.log h).ok && b.ok = true from hmul)
  have hl := hlog.1
  simp only [I.log, Bool.and_eq_true] at hl
  rw [Real.rpow_def_of_pos (hx.pos hl.1.1)]
  exact ((hx.log h).mul hy).exp hok

end JointEntropy.Cert

