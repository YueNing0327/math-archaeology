import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
A shared eight-interval certificate for the exponents 6 and 7.
After removing the factor q, the kernel is a convex polynomial in t = 1-q.
Compare it on each closed interval to an affine minorant of -C log q.
All endpoint comparisons are rational, using Mathlib's bounds for log 2 and 3.
-/

namespace JointEntropy

private noncomputable def poly6 (t : ℝ) : ℝ :=
  (5 / 12) * (t + t^2 + t^3 + t^4 + t^5 + t^6)

private noncomputable def poly7 (t : ℝ) : ℝ :=
  (3 / 7) * (t + t^2 + t^3 + t^4 + t^5 + t^6 + t^7)

private lemma sum6_convex :
    ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => t + t^2 + t^3 + t^4 + t^5 + t^6) :=
  (((((convexOn_id (convex_Ici _)).add (convexOn_pow 2)).add
    (convexOn_pow 3)).add (convexOn_pow 4)).add (convexOn_pow 5)).add (convexOn_pow 6)

private def endpoints (p : ℝ → ℝ) (C a b k d : ℝ) : Prop :=
  p (1-a) ≤ C * (d + 1 - k*a) ∧ p (1-b) ≤ C * (d + 1 - k*b)

private lemma tangent_piece {p : ℝ → ℝ} {C q a b k d : ℝ}
    (hp : ConvexOn ℝ (Set.Ici 0) p) (hC : 0 ≤ C)
    (hq : 0 < q) (ha : a ≤ q) (hb : q ≤ b) (hb1 : b ≤ 1)
    (he : endpoints p C a b k d) (hk : 0 < k) (hd : d ≤ Real.log k) :
    p (1-q) ≤ C * (-Real.log q) := by
  have hc : ConvexOn ℝ (Set.Ici 0) (fun t => p t - (C*k) * t) :=
    hp.sub ((concaveOn_id (convex_Ici _)).smul (c := C*k) (by positivity))
  have hw : 1-q ∈ Set.Icc (1-b) (1-a) :=
    ⟨sub_le_sub_left hb _, sub_le_sub_left ha _⟩
  have hmax := hc.le_max_of_mem_Icc (sub_nonneg.mpr hb1)
    (sub_nonneg.mpr (ha.trans (hb.trans hb1))) hw
  have hu : p (1-q) - (C*k) * (1-q) ≤ C * (d + 1 - k) :=
    hmax.trans (max_le (by linarith only [he.2]) (by linarith only [he.1]))
  have hlog := Real.log_le_sub_one_of_pos (mul_pos hk hq)
  rw [Real.log_mul hk.ne' hq.ne'] at hlog
  linarith only [hu, mul_le_mul_of_nonneg_left hd hC, mul_le_mul_of_nonneg_left hlog hC]

private lemma certificate {p : ℝ → ℝ} {C q : ℝ}
    (hp : ConvexOn ℝ (Set.Ici 0) p) (hC : 0 ≤ C) (h : 0 < q) (h1 : q ≤ 1)
    (e12 : endpoints p C 0     0.09  12 2.4849)
    (e9  : endpoints p C 0.09  0.12  9  2.1972)
    (e8  : endpoints p C 0.12  0.135 8  2.0794)
    (e27 : endpoints p C 0.135 0.16 (27/4) 1.9095)
    (e6  : endpoints p C 0.16  0.21  6  1.7917)
    (e4  : endpoints p C 0.21  0.4   4  1.3862)
    (e2  : endpoints p C 0.4   0.7   2  0.6931)
    (e1  : endpoints p C 0.7   1     1  0) :
    p (1-q) ≤ C * (-Real.log q) := by
  rcases le_total q (0.09 : ℝ) with h₁ | h₁
  · apply tangent_piece hp hC h h.le h₁ (by norm_num) e12 (by norm_num)
    rw [show (12:ℝ) = 4*3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_four_eq]
    linarith only [Real.log_two_gt_d9, Real.log_three_gt_d9]
  rcases le_total q (0.12 : ℝ) with h₂ | h₂
  · apply tangent_piece hp hC h h₁ h₂ (by norm_num) e9 (by norm_num)
    rw [show (9:ℝ) = 3^2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_three_gt_d9]
  rcases le_total q (0.135 : ℝ) with h₃ | h₃
  · apply tangent_piece hp hC h h₂ h₃ (by norm_num) e8 (by norm_num)
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  rcases le_total q (0.16 : ℝ) with h₃' | h₃'
  · apply tangent_piece hp hC h h₃ h₃' (by norm_num) e27 (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq,
      show (27:ℝ) = 3^3 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_three_gt_d9, Real.log_two_lt_d9]
  rcases le_total q (0.21 : ℝ) with h₄ | h₄
  · apply tangent_piece hp hC h h₃' h₄ (by norm_num) e6 (by norm_num)
    rw [show (6:ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_gt_d9, Real.log_three_gt_d9]
  rcases le_total q (0.4 : ℝ) with h₅ | h₅
  · apply tangent_piece hp hC h h₄ h₅ (by norm_num) e4 (by norm_num)
    rw [Real.log_four_eq]
    linarith only [Real.log_two_gt_d9]
  rcases le_total q (0.7 : ℝ) with h₆ | h₆
  · apply tangent_piece hp hC h h₅ h₆ (by norm_num) e2 (by norm_num)
    linarith only [Real.log_two_gt_d9]
  exact tangent_piece hp hC h h₆ h1 le_rfl e1 (by norm_num) (by norm_num)

private lemma poly6_bound {q : ℝ} (h : 0 < q) (h1 : q ≤ 1) :
    poly6 (1-q) ≤ 0.777 * (-Real.log q) := by
  have hc : ConvexOn ℝ (Set.Ici 0) poly6 := sum6_convex.smul (c := 5/12) (by norm_num)
  apply certificate hc (by norm_num) h h1 <;> norm_num [endpoints, poly6]

private lemma poly7_bound {q : ℝ} (h : 0 < q) (h1 : q ≤ 1) :
    poly7 (1-q) ≤ 0.879 * (-Real.log q) := by
  have hc : ConvexOn ℝ (Set.Ici 0) poly7 :=
    (sum6_convex.add (convexOn_pow 7)).smul (c := 3/7) (by norm_num)
  apply certificate hc (by norm_num) h h1 <;> norm_num [endpoints, poly7]

/-- The polynomial kernel with exponent 6 is bounded by 0.777 times twice the
column entropy, including q=0 and q=1. -/
theorem m6_tight {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (5/6 : ℝ) * (1-q) * (1-(1-q)^6) / 2 ≤ (0.777 : ℝ) * Real.negMulLog q := by
  rcases hq.1.eq_or_lt with h | h
  · rw [← h]
    norm_num
  calc
    _ = q * poly6 (1-q) := by unfold poly6; ring
    _ ≤ q * (0.777 * (-Real.log q)) := mul_le_mul_of_nonneg_left (poly6_bound h hq.2) h.le
    _ = _ := by rw [Real.negMulLog_def]; ring

/-- Original joint.md constant. -/
theorem m6_bound {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (5/6 : ℝ) * (1-q) * (1-(1-q)^6) / 2 ≤ (0.78 : ℝ) * Real.negMulLog q :=
  (m6_tight hq).trans (mul_le_mul_of_nonneg_right (by norm_num)
    (Real.negMulLog_nonneg hq.1 hq.2))

/-- The polynomial kernel with exponent 7 is bounded by 0.879 times twice the
column entropy, including q=0 and q=1. -/
theorem m7_bound {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (6/7 : ℝ) * (1-q) * (1-(1-q)^7) / 2 ≤ (0.879 : ℝ) * Real.negMulLog q := by
  rcases hq.1.eq_or_lt with h | h
  · rw [← h]
    norm_num
  calc
    _ = q * poly7 (1-q) := by unfold poly7; ring
    _ ≤ q * (0.879 * (-Real.log q)) := mul_le_mul_of_nonneg_left (poly7_bound h hq.2) h.le
    _ = _ := by rw [Real.negMulLog_def]; ring

end JointEntropy
