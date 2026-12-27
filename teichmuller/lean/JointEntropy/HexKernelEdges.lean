import JointEntropy.HexKernelDefs
import JointEntropy.HexRoofEdges

/-! The two exterior ranges of the six-dimensional height table.
The right cap is uniform in the height and the scale. At u=0 the
entropy vanishes, so the logarithmic estimate is needed only at u>0. -/

namespace JointEntropy.Hex
open Set
open JointEntropy.Grid (disc gamma)

variable {old : Bool} {Q C d p u y m : ℝ}

theorem cap_bound (hp : 1 < p) (hu : u ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y)
    (hy' : Q = 0 ∨ y ≤ Q) :
    (1-u)*(disc p (y*(1-u)^p)-disc p y) ≤ kCap Q*(1-u) := by
  have hr := sub_nonneg.mpr hu.2
  have hp0 := zero_lt_one.trans hp
  have hg : -gamma p ≤ 0 := neg_nonpos.mpr (sub_nonneg.mpr ((div_le_one hp0).mpr hp.le))
  have ht : disc p (y*(1-u)^p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) hg
  have hl : (1+y)⁻¹ ≤ disc p y := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hy)
      (neg_le_neg (sub_le_self 1 (by positivity)))
  rw [mul_comm (1-u)]
  refine mul_le_mul_of_nonneg_right ((sub_le_sub ht hl).trans ?_) hr
  unfold kCap
  split
  · exact sub_le_self _ (by positivity)
  next h =>
    have hq := hy'.resolve_left h
    have hq0 := hy.trans hq
    rw [← one_div]
    refine (sub_le_sub_left (one_div_le_one_div_of_le (by positivity : 0 < 1+y)
      (add_le_add_right hq 1)) 1).trans_eq ?_
    field_simp
    ring

private theorem table (ht : Triple old Q C d) :
    0 ≤ d ∧ d ≤ 1 ∧ 0.508 ≤ C ∧ kCap Q ∈ Icc (0:ℝ) 1 ∧ kCap Q / 2 ≤ 0.90*C ∧
    (if old then 7 else 2 : ℝ) ≤ 12*(C-d*0.30) ∧ (old = true → Q = 0) := by
  rcases ht with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> norm_num [kCap]

private theorem coefficients (ht : Triple old Q C d) (hm : m ∈ Icc (0:ℝ) 0.30) :
    ValidRoof (C-d*m) m (kCap Q) ∧ (if old then 7 else 2 : ℝ) ≤ 12*(C-d*m) ∧
      (old = true → Q = 0) := by
  obtain ⟨hd,hd',hC,hk,hk',hsmall,ho⟩ := table ht
  have hdt := mul_le_mul_of_nonneg_right hd' hm.1
  have hge : C ≤ C-d*m+m := by linarith only [hdt]
  exact ⟨⟨by linarith only [hdt,hm.2,hC], hm.1, hC.trans hge, hk,
    hk'.trans (mul_le_mul_of_nonneg_left hge (by norm_num))⟩,
    hsmall.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hm.2 hd) C) (by norm_num)), ho⟩

theorem valid_roof (ht : Triple false Q C d) (hm : m ∈ Icc (0:ℝ) 0.30) :
    ValidRoof (C-d*m) m (kCap Q) := (coefficients ht hm).1

private theorem entropy_tiny (hu : u ∈ Icc (0:ℝ) 0.001) : 6*u ≤ H u := by
  rcases hu.1.eq_or_lt with h|h
  · rw [← h, H_zero, mul_zero]
  have ht := Real.log_le_log h (hu.2.trans (by norm_num : (0.001:ℝ) ≤ (2^9:ℝ)⁻¹))
  rw [Real.log_inv, Real.log_pow, Nat.cast_ofNat] at ht
  have he : Real.log u ≤ -6 := by linarith only [ht, Real.log_two_gt_d9]
  unfold H Real.negMulLog
  linarith only [mul_le_mul_of_nonneg_left he hu.1]

theorem edge_bound (ht : Triple old Q C d) (hp : p ∈ Icc (7.91633:ℝ) 7.916331)
    (hu : u ∈ Icc (0:ℝ) 1) (hedge : u ≤ 0.001 ∨ 0.90 ≤ u)
    (hy : 0 ≤ y) (hy' : Q = 0 ∨ y ≤ Q) (hm : m ∈ Icc (0:ℝ) 0.30) :
    effective old p y u ≤ 2*reward (C-d*m) m u := by
  obtain ⟨hv,hs,ho⟩ := coefficients ht hm
  have hr := sub_nonneg.mpr hu.2
  rcases hedge with h|h
  · have hleft : effective old p y u ≤ (if old then 7 else 2 : ℝ)*u := by
      cases old
      · exact (refined_small hp ⟨hu.1,h⟩ hy).trans
          (mul_le_mul_of_nonneg_right (by linarith only [hu.1] : 2*(1-u) ≤ 2) hu.1)
      exact kernel_left hp hu
    unfold reward
    linarith only [hleft, mul_le_mul_of_nonneg_right hs hu.1,
      mul_le_mul_of_nonneg_left (entropy_tiny ⟨hu.1,h⟩) hv.ha,
      mul_nonneg hm.1 (mul_nonneg hu.1 hr)]
  have hright : effective old p y u ≤ kCap Q*(1-u) := by
    cases old
    · exact cap_bound (by linarith only [hp.1]) hu hy hy'
    rw [ho rfl, kCap, ite_eq_left rfl, one_mul]
    exact kernel_right hp hu
  have hJ := mul_le_mul_of_nonneg_right h hr
  have hH : u*(1-u) ≤ H u := by
    rw [H_eq_mul_G, mul_comm u]
    exact mul_le_mul_of_nonneg_left (le_G hu) hr
  unfold reward
  linarith only [hright, mul_le_mul_of_nonneg_right hv.hcap hr,
    mul_le_mul_of_nonneg_left (hJ.trans hH) hv.ha, mul_le_mul_of_nonneg_left hJ hm.1]

end JointEntropy.Hex
