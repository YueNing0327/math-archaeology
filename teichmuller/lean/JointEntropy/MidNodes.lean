import JointEntropy.MidNodeDefs
import Mathlib.Tactic.FieldSimp

/-!
Exact integer certificates for unified_mid.md §1, 19 ≤ j ≤ 50.
T/10000 is a lower bound for the time, U/10000 for (1-v)^P.
For the logarithm we exhibit a rational z with v ≤ z^256, then use
log v ≤ 256 log z ≤ 256(z-1). No transcendental rounding is trusted.
The two cost comparisons are cleared by 100*2000*10000²*p and by
b times that number, respectively. P=p/100 and k=h/b; for the last
group (h,b)=(0,1). All closed inequalities reduce in the Lean kernel.
-/

namespace JointEntropy

/-- The actual maximum in the definition of D. The interval in this lemma
contains the image of the whole middle interval under midTime. -/
theorem midD_isGreatest {t : ℝ} (ht : t ∈ Set.Icc (0.21:ℝ) 2.54) :
    IsGreatest ((fun a : ℝ => a*(t-0.21) - a^2/(2*0.153)) '' Set.Icc 0 0.377) (midD t) := by
  constructor
  · refine ⟨0.153*(t-0.21), ⟨by linarith only [ht.1], by linarith only [ht.2]⟩, ?_⟩
    unfold midD
    ring
  · rintro _ ⟨a, _, rfl⟩
    change a*(t-0.21) - a^2/(2*0.153) ≤ midD t
    have he : midD t - (a*(t-0.21) - a^2/(2*0.153)) =
        (a - 0.153*(t-0.21))^2/(2*0.153) := by unfold midD; ring
    rw [← sub_nonneg, he]
    positivity

private def timeTable : List ℕ :=
  [23928, 22963, 22067, 21230, 20446, 19709, 19015, 18359, 17737, 17146, 16584, 16048, 15535, 15045, 14575, 14123,
   13689, 13271, 12868, 12480, 12104, 11741, 11389, 11049, 10719, 10398, 10087, 9784, 9489, 9203, 8924, 8652]

private def timeAt (j : ℕ) := timeTable.getD (j-19) 0

private def timeCheck (j T : ℕ) : Bool := decide (
  2100 ≤ T ∧ j*T < 2560000*j + 1730*(100-j) ∧
  j*(2560000*j)^256 ≤ 100*(2560000*j + 1730*(100-j) - j*T)^256)

private def costCheck (p b h j T U : ℕ) : Bool := decide (
  U ≤ 10000 ∧
  U^100 * 100^p ≤ (100-j)^p * 10000^100 ∧
  800*10000^2*p + (p-100)*(100-j)*(10000-U)*2000*10000 <
    j*p*(2000*10000*T + 153*(T-2100)^2) ∧
  b*(800*10000^2*p + (p-100)*(100-j)*(10000-U)*2000*10000) <
    j*p*(b*2000*10000*T + 1000*h*T^2))

private def groupCheck (p b h : ℕ) (us : List ℕ) : Bool :=
  (List.range' 19 32).all fun j => costCheck p b h j (timeAt j) (us.getD (j-19) 0)

private theorem time_checked :
    ((List.range' 19 32).all fun j => timeCheck j (timeAt j)) = true := by
  decide +kernel

private theorem time_lower {j T : ℕ} (hj : 19 ≤ j) (hj' : j ≤ 50)
    (ht : timeCheck j T = true) :
    2100 ≤ T ∧ (T:ℝ)/10000 ≤ midTime (j/100) := by
  unfold timeCheck at ht
  obtain ⟨ht0, ht1, ht2⟩ := of_decide_eq_true ht
  refine ⟨ht0, ?_⟩
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  let d := 2560000*j
  let z := 2560000*j + 1730*(100-j) - j*T
  have hd : 0 < (d:ℝ) := by unfold d; push_cast; positivity
  have hz : 0 < (z:ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht1
  have he : (j:ℝ)/100 ≤ ((z:ℝ)/d)^256 := by
    rw [div_pow, div_le_div_iff₀ (by norm_num : (0:ℝ) < 100) (by positivity)]
    rw [mul_comm _ (100:ℝ)]
    exact_mod_cast (show j*d^256 ≤ 100*z^256 from ht2)
  have hlog := Real.log_le_log (by positivity : 0 < (j:ℝ)/100) he
  rw [Real.log_pow] at hlog
  have hbound := hlog.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hz hd)) (Nat.cast_nonneg _))
  have heq : ((256:ℕ):ℝ)*((z:ℝ)/d-1) = 0.173*(1-(j:ℝ)/100)/(j/100) - T/10000 := by
    unfold z d
    rw [Nat.cast_sub ht1.le]
    push_cast [Nat.cast_sub (show j ≤ 100 by omega)]
    field_simp
    ring
  rw [heq] at hbound
  unfold midTime
  linarith only [hbound]

private theorem power_lower {j p U : ℕ} (hj : j ≤ 100)
    (hu : U^100 * 100^p ≤ (100-j)^p * 10000^100) :
    (U:ℝ)/10000 ≤ (1-(j:ℝ)/100)^((p:ℝ)/100) := by
  have hv : 0 ≤ 1-(j:ℝ)/100 := by
    have : (j:ℝ) ≤ 100 := by exact_mod_cast hj
    linarith
  refine le_of_pow_le_pow_left₀ (n := 100) (by decide) (Real.rpow_nonneg hv _) ?_
  rw [← Real.rpow_mul_natCast hv, show (p:ℝ)/100*((100:ℕ):ℝ) = p by norm_num,
      Real.rpow_natCast, show 1-(j:ℝ)/100 = ((↑(100-j):ℝ)/100) by
        rw [Nat.cast_sub hj]; push_cast; ring,
      div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hu

private theorem rational_cost {j p T U b h : ℕ}
    (hp : 100 ≤ p) (hb : 0 < b) (hj : j ≤ 100) (ht : 2100 ≤ T)
    (hc : costCheck p b h j T U = true) :
    (U:ℝ)/10000 ≤ (1-(j:ℝ)/100)^((p:ℝ)/100) ∧
    (let k := (h:ℝ)/b
     let v := (j:ℝ)/100
     let t := (T:ℝ)/10000
     let m := (1-1/((p:ℝ)/100))*(1-v)*(1-(U:ℝ)/10000)
     0.004 < v*(t+midD t)-m ∧ 0.004 < v*(t+midQ k t)-m) := by
  unfold costCheck at hc
  obtain ⟨hu, hpow, hD, hQ⟩ := of_decide_eq_true hc
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast hb
  have hd := (Nat.cast_lt (α := ℝ)).mpr hD
  have hq := (Nat.cast_lt (α := ℝ)).mpr hQ
  push_cast [Nat.cast_sub hp, Nat.cast_sub hj, Nat.cast_sub hu, Nat.cast_sub ht] at hd hq
  refine ⟨power_lower hj hpow, ?_, ?_⟩
  · unfold midD
    field_simp
    linarith only [hd]
  · unfold midQ
    field_simp
    linarith only [hq]

private theorem cost_transfer {P v k t y : ℝ} (hp : 1 ≤ P) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hk : 0 ≤ k) (ht0 : 0.21 ≤ t) (ht : t ≤ midTime v) (hy : y ≤ (1-v)^P)
    (hd : 0.004 < v*(t+midD t) - (1-1/P)*(1-v)*(1-y))
    (hq : 0.004 < v*(t+midQ k t) - (1-1/P)*(1-v)*(1-y)) :
    0.004 < v*(midTime v + midD (midTime v)) - kernel P v ∧
    0.004 < v*(midTime v + midQ k (midTime v)) - kernel P v := by
  have hγ : 0 ≤ 1-1/P := sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hp |>.trans
    (by norm_num))
  have hm : kernel P v ≤ (1-1/P)*(1-v)*(1-y) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hy _) (mul_nonneg hγ (sub_nonneg.mpr hv.2))
  have hd' : midD t ≤ midD (midTime v) := by
    unfold midD
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr ht0) (sub_le_sub ht le_rfl) 2) (by norm_num)
  have hq' : midQ k t ≤ midQ k (midTime v) := by
    have ht' : 0 ≤ t := le_trans (by norm_num) ht0
    unfold midQ
    gcongr
  exact ⟨hd.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add ht hd') hv.1) hm),
         hq.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add ht hq') hv.1) hm)⟩

private theorem group_sound {p b h : ℕ} {us : List ℕ} (hp : 100 ≤ p) (hb : 0 < b)
    (hc : groupCheck p b h us = true) :
    MidNodes ((p:ℝ)/100) midD ∧ MidNodes ((p:ℝ)/100) (midQ ((h:ℝ)/b)) := by
  have nodes (j : ℕ) (hj : 19 ≤ j) (hj' : j ≤ 50) :
      let v := (j:ℝ)/100
      0.004 < v*(midTime v + midD (midTime v)) - kernel ((p:ℝ)/100) v ∧
      0.004 < v*(midTime v + midQ ((h:ℝ)/b) (midTime v)) - kernel ((p:ℝ)/100) v := by
    have hmem : j ∈ List.range' 19 32 := by
      rw [List.mem_range']
      exact ⟨j-19, by omega, by omega⟩
    obtain ⟨ht0, ht⟩ := time_lower hj hj' (List.all_eq_true.mp time_checked j hmem)
    unfold groupCheck at hc
    obtain ⟨hy, hd, hq⟩ := rational_cost hp hb (show j ≤ 100 by omega) ht0
      (List.all_eq_true.mp hc j hmem)
    have hP : 1 ≤ (p:ℝ)/100 := by
      have : (100:ℝ) ≤ p := by exact_mod_cast hp
      linarith
    have hv : (j:ℝ)/100 ∈ Set.Icc (0:ℝ) 1 := by
      have : (j:ℝ) ≤ 50 := by exact_mod_cast hj'
      exact ⟨by positivity, by linarith⟩
    have ht' : 0.21 ≤ (timeAt j : ℝ)/10000 := by
      have : (2100:ℝ) ≤ timeAt j := by exact_mod_cast ht0
      linarith
    exact cost_transfer hP hv (by positivity) ht' ht hy hd hq
  exact ⟨fun j h₁ h₂ => (nodes j h₁ h₂).1, fun j h₁ h₂ => (nodes j h₁ h₂).2⟩

private def bounds607 : List ℕ :=
  [2782, 2580, 2391, 2213, 2046, 1890, 1744, 1607, 1480, 1361, 1250, 1147, 1051, 962, 879, 802,
   731, 666, 605, 549, 497, 450, 406, 366, 329, 296, 265, 237, 212, 188, 167, 148]

private theorem checked607 : groupCheck 607 9 1 bounds607 = true := by
  decide +kernel

theorem mid_nodes_607 : MidNodes 6.07 midD ∧ MidNodes 6.07 (midQ (1/9)) := by
  convert group_sound (by decide) (by decide) checked607 using 1 <;> norm_num

private def bounds595 : List ℕ :=
  [2854, 2650, 2459, 2280, 2111, 1953, 1805, 1666, 1537, 1416, 1303, 1197, 1099, 1007, 922, 843,
   770, 702, 639, 581, 528, 478, 433, 391, 352, 317, 285, 255, 228, 204, 181, 161]

private theorem checked595 : groupCheck 595 10 1 bounds595 = true := by
  decide +kernel

theorem mid_nodes_595 : MidNodes 5.95 midD ∧ MidNodes 5.95 (midQ (1/10)) := by
  convert group_sound (by decide) (by decide) checked595 using 1 <;> norm_num

private def bounds586 : List ℕ :=
  [2908, 2704, 2512, 2331, 2161, 2002, 1852, 1712, 1581, 1458, 1343, 1236, 1136, 1043, 956, 876,
   801, 731, 667, 607, 552, 501, 454, 410, 371, 334, 300, 270, 242, 216, 193, 172]

private theorem checked586 : groupCheck 586 12 1 bounds586 = true := by
  decide +kernel

theorem mid_nodes_586 : MidNodes 5.86 midD ∧ MidNodes 5.86 (midQ (1/12)) := by
  convert group_sound (by decide) (by decide) checked586 using 1 <;> norm_num

private def bounds573 : List ℕ :=
  [2989, 2784, 2590, 2408, 2236, 2075, 1923, 1781, 1647, 1522, 1405, 1295, 1192, 1097, 1007, 924,
   847, 775, 708, 646, 588, 535, 486, 441, 399, 360, 325, 292, 263, 235, 211, 188]

private theorem checked573 : groupCheck 573 14 1 bounds573 = true := by
  decide +kernel

theorem mid_nodes_573 : MidNodes 5.73 midD ∧ MidNodes 5.73 (midQ (1/14)) := by
  convert group_sound (by decide) (by decide) checked573 using 1 <;> norm_num

private def bounds563 : List ℕ :=
  [3053, 2847, 2652, 2468, 2295, 2132, 1979, 1835, 1700, 1573, 1454, 1342, 1237, 1140, 1049, 963,
   884, 810, 741, 677, 618, 563, 512, 465, 422, 382, 345, 311, 280, 251, 225, 201]

private theorem checked563 : groupCheck 563 17 1 bounds563 = true := by
  decide +kernel

theorem mid_nodes_563 : MidNodes 5.63 midD ∧ MidNodes 5.63 (midQ (1/17)) := by
  convert group_sound (by decide) (by decide) checked563 using 1 <;> norm_num

private def bounds553 : List ℕ :=
  [3118, 2911, 2715, 2530, 2356, 2192, 2037, 1891, 1754, 1625, 1504, 1391, 1284, 1185, 1091, 1004,
   923, 847, 776, 711, 649, 593, 540, 491, 446, 405, 366, 331, 298, 268, 241, 216]

private theorem checked553 : groupCheck 553 22 1 bounds553 = true := by
  decide +kernel

theorem mid_nodes_553 : MidNodes 5.53 midD ∧ MidNodes 5.53 (midQ (1/22)) := by
  convert group_sound (by decide) (by decide) checked553 using 1 <;> norm_num

private def bounds543 : List ℕ :=
  [3184, 2976, 2780, 2594, 2419, 2253, 2096, 1949, 1810, 1680, 1557, 1441, 1333, 1231, 1136, 1047,
   964, 886, 813, 745, 682, 624, 569, 519, 472, 429, 389, 352, 318, 287, 258, 231]

private theorem checked543 : groupCheck 543 31 1 bounds543 = true := by
  decide +kernel

theorem mid_nodes_543 : MidNodes 5.43 midD ∧ MidNodes 5.43 (midQ (1/31)) := by
  convert group_sound (by decide) (by decide) checked543 using 1 <;> norm_num

private def bounds533 : List ℕ :=
  [3252, 3044, 2846, 2659, 2483, 2315, 2158, 2009, 1868, 1736, 1611, 1494, 1383, 1280, 1182, 1091,
   1006, 926, 852, 782, 717, 656, 600, 548, 499, 454, 413, 374, 339, 306, 276, 248]

private theorem checked533 : groupCheck 533 51 1 bounds533 = true := by
  decide +kernel

theorem mid_nodes_533 : MidNodes 5.33 midD ∧ MidNodes 5.33 (midQ (1/51)) := by
  convert group_sound (by decide) (by decide) checked533 using 1 <;> norm_num

private def bounds523 : List ℕ :=
  [3321, 3112, 2914, 2726, 2548, 2380, 2221, 2070, 1928, 1794, 1667, 1548, 1436, 1330, 1231, 1138,
   1050, 968, 892, 820, 753, 691, 633, 579, 528, 481, 438, 398, 361, 327, 295, 266]

private theorem checked523 : groupCheck 523 120 1 bounds523 = true := by
  decide +kernel

theorem mid_nodes_523 : MidNodes 5.23 midD ∧ MidNodes 5.23 (midQ (1/120)) := by
  convert group_sound (by decide) (by decide) checked523 using 1 <;> norm_num

private def bounds515 : List ℕ :=
  [3378, 3168, 2970, 2781, 2602, 2433, 2272, 2121, 1977, 1841, 1713, 1593, 1479, 1372, 1271, 1176,
   1087, 1004, 925, 852, 784, 720, 660, 604, 553, 504, 460, 418, 380, 344, 311, 281]

private theorem checked515 : groupCheck 515 1 0 bounds515 = true := by
  decide +kernel

theorem mid_nodes_515 : MidNodes 5.15 midD ∧ MidNodes 5.15 (midQ 0) := by
  convert group_sound (by decide) (by decide) checked515 using 1 <;> norm_num

end JointEntropy
