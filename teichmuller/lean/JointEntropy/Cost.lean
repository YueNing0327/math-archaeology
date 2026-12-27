import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp

/-!
The cost of comparing two rows sampled with opposite weights.  We use
1/32 and either 5/6 or 6/7 as cutoffs, so only the *upper* price bound ρ ≤ 1/8 is needed.
-/

namespace JointEntropy

private lemma short_entropy {q : ℝ} (hq : 0 ≤ q) (h : q ≤ 1/32) :
    (69/20) * q ≤ Real.negMulLog q := by
  rcases eq_or_lt_of_le hq with rfl | hq'
  · simp
  have h32 : Real.log (1/32) = -5 * Real.log 2 := by
    rw [show (1/32 : ℝ) = ((2:ℝ)^5)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  have hlog := Real.log_le_log hq' h
  rw [h32] at hlog
  have hneg : 69/20 ≤ -Real.log q := by linarith only [hlog, Real.log_two_gt_d9]
  rw [Real.negMulLog_def]
  linarith only [mul_le_mul_of_nonneg_right hneg hq]

private lemma quadratic_entropy {q : ℝ} (hq : 0 ≤ q) :
    q * (1-q) ≤ Real.negMulLog q := by
  rcases eq_or_lt_of_le hq with rfl | hq'
  · simp
  rw [Real.negMulLog_def]
  linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq') hq]

private lemma middle_entropy {q : ℝ} (hq : q ∈ Set.Icc (1/32 : ℝ) (6/7)) :
    (69/20) * (1/32) ≤ Real.negMulLog q := by
  have hc := Real.concaveOn_negMulLog.min_le_of_mem_Icc
    (by norm_num : (1/32 : ℝ) ∈ Set.Ici (0 : ℝ))
    (by norm_num : (6/7 : ℝ) ∈ Set.Ici (0 : ℝ)) hq
  refine le_trans (le_min ?_ ?_) hc
  · exact short_entropy (by norm_num) le_rfl
  · linarith only [quadratic_entropy (by norm_num : (0 : ℝ) ≤ 6/7)]

/-- The three alternatives for the middle range, after multiplying by M. -/
private lemma cost_envelope {A B M K : ℝ} (hM : 0 < M)
    (ha : A ∈ Set.Icc (0:ℝ) M) (hb : B ∈ Set.Icc (0:ℝ) M)
    (h₁ : B/8 ≤ K) (h₂ : M/10 ≤ K) (h₃ : min A (M-B)/2 ≤ K) :
    A*(M-B)/2 + B*(M-A)/8 ≤ K*M := by
  rcases le_total (4*M) (5*B) with h | h
  · linarith only [mul_nonneg ha.1 (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_right h₁ hM.le]
  rcases le_total (5*A) M with h' | h'
  · linarith only [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_right h₂ hM.le]
  have hmin := mul_le_mul_of_nonneg_right h₃ hM.le
  rcases le_total A (M-B) with ht | ht
  · rw [min_eq_left ht] at hmin
    linarith only [mul_nonneg hb.1 (sub_nonneg.mpr h'), hmin]
  · rw [min_eq_right ht] at hmin
    linarith only [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr h), hmin]

/-- The same algebra works for both exponents. The cutoff r only enters the
bounds for very long columns and for the reverse cost in the middle. -/
private lemma cost_from_ranges {q A B M ρ C r : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hM : 0 < M) (hρ : ρ ∈ Set.Icc (0:ℝ) (1/8))
    (ha : A ∈ Set.Icc (0:ℝ) M) (hb : B ∈ Set.Icc (0:ℝ) M)
    (hC : 0 ≤ C) (hr : r ≤ 6/7)
    (hs : A/2 + B/8 ≤ C * (69/20 * q))
    (hl : (M-B)/2 + (M-A)/8 ≤ C * (r * (1-q)))
    (hB : B/8 ≤ C * (q * (1-r)))
    (hM' : M/10 ≤ C * (69/20 * (1/32)))
    (hmin : min A (M-B)/2 ≤ C * Real.negMulLog q) :
    (1/2:ℝ)*A*(1-B/M)+ρ*B*(1-A/M) ≤ C*Real.negMulLog q := by
  apply (mul_le_mul_iff_left₀ hM).mp
  rw [show ((1/2:ℝ)*A*(1-B/M)+ρ*B*(1-A/M))*M =
    A*(M-B)/2 + ρ*B*(M-A) by field_simp]
  have hab := mul_nonneg ha.1 hb.1
  have hρ' : ρ*B*(M-A) ≤ B*(M-A)/8 := by
    linarith only [mul_le_mul_of_nonneg_right hρ.2
      (mul_nonneg hb.1 (sub_nonneg.mpr ha.2))]
  refine le_trans (add_le_add le_rfl hρ') ?_
  rcases le_total q (1/32) with h | h
  · have hshort := hs.trans (mul_le_mul_of_nonneg_left (short_entropy hq.1 h) hC)
    linarith only [hab, mul_le_mul_of_nonneg_right hshort hM.le]
  rcases le_total r q with h' | h'
  · have hlong := hl.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hq.2)).trans (quadratic_entropy hq.1)) hC)
    linarith only [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2),
      mul_le_mul_of_nonneg_right hlong hM.le]
  apply cost_envelope hM ha hb
  · exact hB.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (sub_le_sub_left h' 1) hq.1).trans (quadratic_entropy hq.1)) hC)
  · exact hM'.trans (mul_le_mul_of_nonneg_left (middle_entropy ⟨h, h'.trans hr⟩) hC)
  · exact hmin

/-- Uniform six-exponent comparison for any C ≥ 0.777 satisfying its own
numerical hypothesis. In particular the old C = 0.78 input still suffices. -/
theorem cost_bound_six {q A B M ρ C : ℝ} (hC : 0.777 ≤ C) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hM : 0 < M) (hM' : M ≤ 5/6) (hρ : ρ ∈ Set.Icc (0:ℝ) (1/8))
    (ha : A ∈ Set.Icc (0:ℝ) M) (hb : B ∈ Set.Icc (0:ℝ) M)
    (hs : A + 6*B ≤ 5*q) (hl : (M-A)+6*(M-B) ≤ 5*(1-q))
    (hmin : min A (M-B) ≤ 5/6*(1-q)*(1-(1-q)^6))
    (hnum : (5/6:ℝ)*(1-q)*(1-(1-q)^6)/2 ≤ C*Real.negMulLog q) :
    (1/2:ℝ)*A*(1-B/M)+ρ*B*(1-A/M) ≤ C*Real.negMulLog q := by
  apply cost_from_ranges (C := C) (r := 5/6) hq hM hρ ha hb (by linarith only [hC]) (by norm_num)
  · linarith only [hs, hb.1, hq.1, mul_le_mul_of_nonneg_right hC hq.1]
  · linarith only [hl, hb.2, hq.2, mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hq.2)]
  · linarith only [hs, ha.1, hq.1, mul_le_mul_of_nonneg_right hC hq.1]
  · linarith only [hM', hC]
  · linarith only [hmin, hnum]

/-- Single-column cost bound for the second-layer estimate.  The last premise
is the scalar numerical estimate `m6_bound` in Numeric.lean. -/
theorem cost_bound {q A B M ρ : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hM : 0 < M) (hM' : M ≤ 5/6) (hρ : ρ ∈ Set.Icc (0:ℝ) (1/8))
    (ha : A ∈ Set.Icc (0:ℝ) M) (hb : B ∈ Set.Icc (0:ℝ) M)
    (hs : A + 6*B ≤ 5*q) (hl : (M-A)+6*(M-B) ≤ 5*(1-q))
    (hmin : min A (M-B) ≤ 5/6*(1-q)*(1-(1-q)^6))
    (hnum : (5/6:ℝ)*(1-q)*(1-(1-q)^6)/2 ≤ (0.78:ℝ)*Real.negMulLog q) :
    (1/2:ℝ)*A*(1-B/M)+ρ*B*(1-A/M) ≤ 0.78*Real.negMulLog q :=
  cost_bound_six (by norm_num) hq hM hM' hρ ha hb hs hl hmin hnum

/-- The same cost estimate at exponent 7. -/
theorem cost_bound_seven {q A B M ρ : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hM : 0 < M) (hM' : M ≤ 6/7) (hρ : ρ ∈ Set.Icc (0:ℝ) (1/8))
    (ha : A ∈ Set.Icc (0:ℝ) M) (hb : B ∈ Set.Icc (0:ℝ) M)
    (hs : A + 7*B ≤ 6*q) (hl : (M-A)+7*(M-B) ≤ 6*(1-q))
    (hmin : min A (M-B) ≤ 6/7*(1-q)*(1-(1-q)^7))
    (hnum : (6/7:ℝ)*(1-q)*(1-(1-q)^7)/2 ≤ (0.879:ℝ)*Real.negMulLog q) :
    (1/2:ℝ)*A*(1-B/M)+ρ*B*(1-A/M) ≤ 0.879*Real.negMulLog q := by
  apply cost_from_ranges (C := 0.879) (r := 6/7) hq hM hρ ha hb (by norm_num) (by norm_num)
  · linarith only [hs, hb.1, hq.1]
  · linarith only [hl, hb.2, hq.2]
  · linarith only [hs, ha.1, hq.1]
  · linarith only [hM']
  · linarith only [hmin, hnum]

/-- Concavity in the complementary mass: c times (z minus z^(n+1)). -/
theorem kernel_nat_min (n : ℕ) {c t q r : ℝ} (hc : 0 ≤ c)
    (ht : 0 ≤ t) (htq : t ≤ q) (hqr : q ≤ r) (hr : r ≤ 1) :
    min (c*(1-t)*(1-(1-t)^n)) (c*(1-r)*(1-(1-r)^n)) ≤
      c*(1-q)*(1-(1-q)^n) := by
  have hconc : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (fun z => c*z*(1-z^n)) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := (convexOn_pow (𝕜 := ℝ) (n+1)).2 hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul, pow_succ] at h ⊢
    linarith only [mul_le_mul_of_nonneg_left h hc]
  rw [min_comm]
  exact hconc.min_le_of_mem_Icc
    (show 1-r ∈ Set.Icc (0:ℝ) 1 by constructor <;> linarith)
    (show 1-t ∈ Set.Icc (0:ℝ) 1 by constructor <;> linarith)
    (show 1-q ∈ Set.Icc (1-r) (1-t) by constructor <;> linarith)

theorem m6_min {t q r : ℝ} (ht : 0 ≤ t) (htq : t ≤ q) (hqr : q ≤ r) (hr : r ≤ 1) :
    min (5/6*(1-t)*(1-(1-t)^6)) (5/6*(1-r)*(1-(1-r)^6)) ≤
      5/6*(1-q)*(1-(1-q)^6) :=
  kernel_nat_min 6 (by norm_num) ht htq hqr hr

theorem m7_min {t q r : ℝ} (ht : 0 ≤ t) (htq : t ≤ q) (hqr : q ≤ r) (hr : r ≤ 1) :
    min (6/7*(1-t)*(1-(1-t)^7)) (6/7*(1-r)*(1-(1-r)^7)) ≤
      6/7*(1-q)*(1-(1-q)^7) :=
  kernel_nat_min 7 (by norm_num) ht htq hqr hr

end JointEntropy
