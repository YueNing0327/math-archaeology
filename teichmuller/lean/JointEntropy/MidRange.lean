import JointEntropy.RectThreshold
import JointEntropy.RectOpt
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Range of the rectangular threshold for the unified n ≥ 11 argument
(unified_mid.md §1). All comparisons in the table are rational after
raising positive quantities to integer powers.
-/
noncomputable section
open Set JointEntropy
namespace Teichmuller

variable {n : ℕ} {v : ℝ}

/-- Test the logarithm against the actual minimizing last width b.
The two factors contribute at least log(2b/v) and log(1/b), respectively.
This avoids a separate estimate for the narrow branch. -/
theorem log_le_rectCap (hn : 3 ≤ n) (hv : v ∈ Ioc (0:ℝ) 1) :
    Real.log (2/v) ≤ rectCap n v := by
  let b := rectArgmin n v
  let k := (n:ℝ) - 1 - 1
  obtain ⟨hb, _, he, _⟩ := rectArgmin_spec hn hv
  have hk : 0 < k := by
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    unfold k
    linarith only [hn']
  have hb0 : 0 < b := hb.1
  have hv0 := hv.1
  have hbase : 0 < 2*b/v := by positivity
  have hx := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hbase (1/k))
  rw [Real.log_rpow hbase, one_div, inv_mul_le_iff₀ hk, ← one_div] at hx
  have hy := Real.log_le_sub_one_of_pos (show 0 < 1/b by positivity)
  have h1 : 1 ≤ 1/b := (one_le_div hb0).mpr hb.2
  have hid : Real.log (2/v) = Real.log (2*b/v) + Real.log (1/b) := by
    rw [← Real.log_mul hbase.ne' (by positivity)]
    congr 1
    field_simp
  rw [← he, hid]
  change _ ≤ k * (2*b/v)^(1/k) + 2/b - (((n:ℝ)-1)+1)
  have hk' : (n:ℝ)-1+1 = k + 2 := by unfold k; ring
  rw [hk', show (2:ℝ)/b = 2 * (1/b) by ring]
  linarith only [hx, hy, h1]

private def poly5 (t : ℝ) := (4/5) * (t + t^2 + t^3 + t^4 + t^5)

/-- On one interval, convexity reduces the improvement over the tangent
log(2k) + 1 - kv to two rational endpoint inequalities. -/
private theorem five_piece {a b k d : ℝ} (hv : 0 < v)
    (ha : a ≤ v) (hb : v ≤ b) (hb1 : b ≤ 1) (hk : 0 < k)
    (hd : d ≤ Real.log (2*k))
    (hl : poly5 (1-a) ≤ d + 1 - k*a) (hr : poly5 (1-b) ≤ d + 1 - k*b) :
    poly5 (1-v) ≤ Real.log (2/v) := by
  have hc : ConvexOn ℝ (Ici 0) poly5 :=
    ((((convexOn_id (convex_Ici _)).add (convexOn_pow 2)).add
      (convexOn_pow 3)).add (convexOn_pow 4) |>.add
      (convexOn_pow 5)).smul (c := 4/5) (by norm_num)
  have hs : ConvexOn ℝ (Ici 0) (fun t => poly5 t - k*t) :=
    hc.sub ((concaveOn_id (convex_Ici _)).smul hk.le)
  have hw : 1-v ∈ Icc (1-b) (1-a) := ⟨sub_le_sub_left hb _, sub_le_sub_left ha _⟩
  have hmax := hs.le_max_of_mem_Icc (sub_nonneg.mpr hb1)
    (sub_nonneg.mpr (ha.trans (hb.trans hb1))) hw
  have hu : poly5 (1-v) - k*(1-v) ≤ d + 1 - k :=
    hmax.trans (max_le (by linarith only [hr]) (by linarith only [hl]))
  have hlog := Real.log_le_sub_one_of_pos (mul_pos hk hv)
  rw [Real.log_mul hk.ne' hv.ne'] at hlog
  rw [Real.log_mul (by norm_num) hk.ne'] at hd
  rw [Real.log_div (by norm_num) hv.ne']
  linarith only [hu, hlog, hd]

theorem heightFactor_five_le_log (hv : v ∈ Ioc (0:ℝ) 1) :
    heightFactor 5 v ≤ Real.log (2/v) := by
  have hv0 := hv.1
  have he : heightFactor 5 v = poly5 (1-v) := by
    unfold heightFactor poly5
    rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast, Nat.cast_ofNat]
    field_simp
    ring
  rw [he]
  rcases le_total v 0.10 with h₁ | h₁
  · refine five_piece (k := 12) (d := 3.178) hv0 hv0.le h₁ (by norm_num) (by norm_num)
      ?_ (by norm_num [poly5]) (by norm_num [poly5])
    rw [show (2:ℝ)*12 = 2^3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_two_gt_d9, Real.log_three_gt_d9]
  rcases le_total v 0.16 with h₂ | h₂
  · refine five_piece (k := 8) (d := 2.7725) hv0 h₁ h₂ (by norm_num) (by norm_num)
      ?_ (by norm_num [poly5]) (by norm_num [poly5])
    rw [show (2:ℝ)*8 = 2^4 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_two_gt_d9]
  rcases le_total v 0.30 with h₃ | h₃
  · refine five_piece (k := 6) (d := 2.4849) hv0 h₂ h₃ (by norm_num) (by norm_num)
      ?_ (by norm_num [poly5]) (by norm_num [poly5])
    rw [show (2:ℝ)*6 = 4*3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_four_eq]
    linarith only [Real.log_two_gt_d9, Real.log_three_gt_d9]
  refine five_piece (k := 2) (d := 1.3862) hv0 h₃ hv.2 le_rfl (by norm_num)
    ?_ (by norm_num [poly5]) (by norm_num [poly5])
  rw [show (2:ℝ)*2 = 4 by norm_num, Real.log_four_eq]
  linarith only [Real.log_two_gt_d9]

theorem rect_five (hn : 3 ≤ n) : RectTest n 5 :=
  ⟨by norm_num, fun _ hv => (heightFactor_five_le_log hv).trans (log_le_rectCap hn hv)⟩

theorem five_le_R (hn : 3 ≤ n) : 5 ≤ R n :=
  (rect_greatest hn).2 (rect_five hn)

/-- Use b=1 at width 0.11 in dimension r+2; monotonicity gives the
same upper bound in every higher dimension. -/
private theorem cap_witness {r : ℕ} {y : ℝ} (hr : 1 ≤ r) (hn : r+2 ≤ n)
    (hy : 0 ≤ y) (hpow : 2/(0.11:ℝ) < (1+y/r)^r) :
    rectCap n 0.11 < y := by
  have hv : (0.11:ℝ) ∈ Ioc (0:ℝ) 1 := by norm_num
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr
  have hk : 3 ≤ r+2 := by omega
  have root : (2/(0.11:ℝ))^(1/(r:ℝ)) < 1+y/r := by
    apply lt_of_pow_lt_pow_left₀ r (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num), one_div, inv_mul_cancel₀ hr0.ne', Real.rpow_one]
    exact hpow
  have h := mul_lt_mul_of_pos_left root hr0
  rw [mul_add, mul_one, mul_div_cancel₀ _ hr0.ne'] at h
  refine (rectCap_antitoneOn hv (mem_Ici.mpr hk) (mem_Ici.mpr (hk.trans hn)) hn).trans_lt ?_
  refine (rectCap_le_cost hk hv (b := 1) (by norm_num)).trans_lt ?_
  simp only [rectCost, Nat.cast_add, Nat.cast_ofNat, mul_one, div_one,
    show (r:ℝ) + 2 - 1 - 1 = (r:ℝ) by ring]
  linarith only [h]

set_option maxRecDepth 4096 in
/-- Clear the real exponent P = k/100 exactly. The positivity of the
comparison base is needed because the clearing power is even. -/
private theorem mid_upper {r k : ℕ} {P y : ℝ} (hr : 1 ≤ r) (hn : r+2 ≤ n)
    (hp : 1 < P) (hk : P*100 = (k:ℝ)) (hy : 0 ≤ y)
    (hpow : 2/(0.11:ℝ) < (1+y/r)^r)
    (hc : 0 ≤ 1 - y / ((1-1/P)*0.89/0.11))
    (hroot : (0.89:ℝ)^k < (1 - y / ((1-1/P)*0.89/0.11))^100) :
    R n < P := by
  have hP : 0 < P := zero_lt_one.trans hp
  have hg : 0 < 1-1/P := sub_pos.mpr ((div_lt_one hP).mpr hp)
  have hC : 0 < (1-1/P)*0.89/0.11 := by positivity
  have hbase : (0.89:ℝ)^P < 1-y/((1-1/P)*0.89/0.11) := by
    apply lt_of_pow_lt_pow_left₀ 100 hc
    rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat, hk, Real.rpow_natCast]
    exact hroot
  have hcost : y < heightFactor P 0.11 := by
    unfold heightFactor
    rw [show (1:ℝ)-0.11 = 0.89 by norm_num, mul_comm, ← div_lt_iff₀ hC]
    linarith only [hbase]
  by_contra! hle
  have ht := ((rect_iff (by omega : 3 ≤ n) hp.le).mpr hle).2 0.11 (by norm_num)
  exact hcost.not_ge (ht.trans (cap_witness hr hn hy hpow).le)

-- Each row verifies two strict inequalities by integer arithmetic in the kernel.
-- The subscript is the lower endpoint in r = n - 2.
set_option exponentiation.threshold 1024
theorem mid_upper_9 (hn : 11 ≤ n) : R n < 6.07 := by
  apply mid_upper (r := 9) (k := 607) (y := 3.424) (by norm_num) hn <;> norm_num

theorem mid_upper_10 (hn : 12 ≤ n) : R n < 5.95 := by
  apply mid_upper (r := 10) (k := 595) (y := 3.365) (by norm_num) hn <;> norm_num

theorem mid_upper_11 (hn : 13 ≤ n) : R n < 5.86 := by
  apply mid_upper (r := 11) (k := 586) (y := 3.319) (by norm_num) hn <;> norm_num

theorem mid_upper_13 (hn : 15 ≤ n) : R n < 5.73 := by
  apply mid_upper (r := 13) (k := 573) (y := 3.251) (by norm_num) hn <;> norm_num

theorem mid_upper_15 (hn : 17 ≤ n) : R n < 5.63 := by
  apply mid_upper (r := 15) (k := 563) (y := 3.200) (by norm_num) hn <;> norm_num

theorem mid_upper_18 (hn : 20 ≤ n) : R n < 5.53 := by
  apply mid_upper (r := 18) (k := 553) (y := 3.148) (by norm_num) hn <;> norm_num

theorem mid_upper_23 (hn : 25 ≤ n) : R n < 5.43 := by
  apply mid_upper (r := 23) (k := 543) (y := 3.093) (by norm_num) hn <;> norm_num

theorem mid_upper_32 (hn : 34 ≤ n) : R n < 5.33 := by
  apply mid_upper (r := 32) (k := 533) (y := 3.038) (by norm_num) hn <;> norm_num

theorem mid_upper_52 (hn : 54 ≤ n) : R n < 5.23 := by
  apply mid_upper (r := 52) (k := 523) (y := 2.984) (by norm_num) hn <;> norm_num

theorem mid_upper_121 (hn : 123 ≤ n) : R n < 5.15 := by
  apply mid_upper (r := 121) (k := 515) (y := 2.939) (by norm_num) hn <;> norm_num

theorem mid_range (hn : 11 ≤ n) : R n ∈ Ico (5:ℝ) 6.07 :=
  ⟨five_le_R (by omega), mid_upper_9 hn⟩

/-- Exhaustive dispatch by r, with no finite cutoff in the final case. -/
theorem mid_range_table {r : ℕ} (hr : 9 ≤ r) :
    R (r+2) < (if r < 10 then 6.07 else if r < 11 then 5.95 else
      if r < 13 then 5.86 else if r < 15 then 5.73 else if r < 18 then 5.63 else
      if r < 23 then 5.53 else if r < 32 then 5.43 else if r < 52 then 5.33 else
      if r < 121 then 5.23 else 5.15) := by
  split
  · exact mid_upper_9 (by omega)
  split
  · exact mid_upper_10 (by omega)
  split
  · exact mid_upper_11 (by omega)
  split
  · exact mid_upper_13 (by omega)
  split
  · exact mid_upper_15 (by omega)
  split
  · exact mid_upper_18 (by omega)
  split
  · exact mid_upper_23 (by omega)
  split
  · exact mid_upper_32 (by omega)
  split
  · exact mid_upper_52 (by omega)
  · exact mid_upper_121 (by omega)

end Teichmuller
