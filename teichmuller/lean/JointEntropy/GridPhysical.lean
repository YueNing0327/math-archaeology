import JointEntropy.GridNormal
import JointEntropy.GridFaceRow
import JointEntropy.FlowSettlement

/-! Discharge the normal row on every measurable positive-orthant
patch of the normalized unit face. Only here, after proving the sharper
merged-row test, do we replace qHat by the actual marginal. -/
noncomputable section
open MeasureTheory Set Function Teichmuller
namespace JointEntropy.Grid
variable {d r : ℕ} {p : ℝ} {a : Table (d+1)} {S : Set (Pt d)}

theorem unitCost_nonneg {R : ℝ} (hr : 9 ≤ R) {A : Set ℝ} (hA : A ⊆ Ioo 0 1) :
    0 ≤ unitCost (midB R) A := by
  have hv : volume.real A ≤ 1 := by
    simpa [Real.volume_real_Ioo] using measureReal_mono (μ := volume) hA measure_Ioo_lt_top.ne
  refine add_nonneg ?_ (midB_nonneg hr _)
  rw [mid_verticalCost_eq]
  exact sub_nonneg.mpr ((Real.log_nonpos measureReal_nonneg hv).trans
    (div_nonneg (mul_nonneg (by linarith only [Real.log_two_gt_d9])
      (height_at_bounds (by norm_num) _).1) measureReal_nonneg))

theorem normal_physical (hr : 9 ≤ r) (hp : p ∈ Ioc 1 (Teichmuller.R (r+2)))
    (ha : Positive a) (k : Fin (d+1)) (hS : MeasurableSet S) (hs : S ⊆ unit d) :
    (∫ x in S, edgeMean a p k k - radial a p k (k.insertNth 1 x)) ≤
      ∑ j, marginal a p k (k.succAbove j) * ∫ x in S, unitCost (midB r) (fiber S j x) := by
  let C := (a k k)^(1/p)
  let c := relative a k
  have hc := relative_nonneg ha k
  have hC : 0 ≤ C := Real.rpow_nonneg (ha k k).le _
  have he (x : Pt d) (hx : x ∈ S) :
      edgeMean a p k k - radial a p k (k.insertNth 1 x) =
        C*(gMean p c - disc p (powerSum p c x)) := by
    have ht : (fun j => |(k.insertNth 1 x : Pt (d+1)) (k.succAbove j)|) = x := by
      ext j
      rw [Fin.insertNth_apply_succAbove, abs_of_nonneg ((unit_sub d (hs hx)).1 j)]
    rw [edgeMean_eq ha hp.1, radial_eq ha hp.1 k (Fin.insertNth_apply_same ..), ht, mul_sub]
  rw [setIntegral_congr_fun hS he, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mid_normal hr hp hc S hS hs) hC).trans ?_
  rw [Finset.mul_sum]
  have hr' : (9:ℝ) ≤ r := by exact_mod_cast hr
  refine Finset.sum_le_sum fun j _ => ?_
  rw [marginal_eq ha hp.1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (qHat_bounds hp.1 hc j).2 hC)
    (integral_nonneg fun x => unitCost_nonneg hr' (invoice_fiber_sub hs j x))

theorem mid_normal_endpoint {n : ℕ} (hn : 11 ≤ n) {c : Pt d} (hc : 0 ≤ c) :
    NormalTest (Teichmuller.R n) c (midB ((n:ℝ)-2)) := by
  have hp := (Teichmuller.mid_range hn).1
  have he : n = (n-2)+2 := by omega
  have h : Teichmuller.R n ≤ Teichmuller.R (n-2+2) := le_of_eq (congrArg _ he)
  rw [show (n:ℝ)-2 = ((n-2:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num]
  exact mid_normal (by omega) ⟨by linarith only [hp],h⟩ hc

end JointEntropy.Grid

