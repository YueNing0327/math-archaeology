import JointEntropy.HexRoofDefs
import JointEntropy.Scale

/-! Linear edge bounds for six-height.md §2 and six-height-dual.md §4.
Instead of optimizing over y, bound the derivative at every scale.
The tangent to (1+x)^(11/6) at x=6/5 gives a uniform slope bound. -/
open Set
namespace JointEntropy.Hex
open JointEntropy.Grid (disc gamma)
variable {p u r s y x : ℝ}

private theorem tangent (hx : 0 ≤ x) : 3.5*x ≤ (1+x)^(11/6:ℝ) := by
  have hc : (4.2:ℝ) ≤ (2.2:ℝ)^(11/6:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
      show (11/6:ℝ)*6 = ((11:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have ht := one_add_mul_self_le_rpow_one_add (s := (1+x)/2.2-1)
    (by linarith only [show 0 ≤ (1+x)/2.2 by positivity]) (by norm_num : (1:ℝ) ≤ 11/6)
  rw [add_sub_cancel, Real.div_rpow (by positivity) (by norm_num),
    le_div_iff₀ (by positivity)] at ht
  refine le_trans ?_ ht
  rw [show 1 + 11/6*((1+x)/2.2-1) = 5/6*x by ring]
  exact (le_of_eq (by ring : 3.5*x = 5/6*x*4.2)).trans
    (mul_le_mul_of_nonneg_left hc (by positivity))

private theorem slope_bound (hp : p ∈ Icc (6:ℝ) 7.92) (hx : 0 ≤ x) :
    (p-1)*x / (1+x)^(gamma p+1) ≤ 1.98 := by
  have hp0 : 0 < p := by linarith only [hp.1]
  have hg : 11/6 ≤ gamma p+1 := by
    unfold gamma
    linarith only [(div_le_iff₀ hp0).mpr
      (show 1 ≤ (1/6:ℝ)*p by linarith only [hp.1])]
  rw [div_le_iff₀ (by positivity)]
  have h := (tangent hx).trans
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hx) hg)
  linarith only [h, mul_le_mul_of_nonneg_right hp.2 hx, hx]

private theorem disc_deriv (hp : 0 < p) (hy : 0 ≤ y) (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => disc p (y*t^p))
      (-((p-1)*(y*s^p)/(1+y*s^p)^(gamma p+1))/s) s := by
  have h := (((hasDerivAt_id' s).rpow_const (p := p) (.inl hs.ne')).const_mul y).const_add 1
  have hb : 0 < 1+y*s^p := by positivity
  convert h.rpow_const (p := -gamma p) (.inl hb.ne') using 1
  · rfl
  rw [Real.rpow_sub_one hs.ne', show -gamma p-1 = -(gamma p+1) by ring, Real.rpow_neg hb.le]
  unfold gamma
  field_simp

/-- Multiplying by the fixed lower endpoint r cancels the reciprocal
in the scale derivative. The case r=0 is an identity. -/
theorem refined_linear (hp : p ∈ Icc (6:ℝ) 7.92) (hr : r ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y) :
    r*(disc p (y*r^p)-disc p y) ≤ 1.98*(1-r) := by
  rcases hr.1.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; norm_num
  let f (s : ℝ) := r * disc p (y*s^p) + 1.98*s
  let L (s : ℝ) := (p-1)*(y*s^p)/(1+y*s^p)^(gamma p+1)
  let f' (s : ℝ) := r*(-L s/s)+1.98
  have hd (s : ℝ) (hs : s ∈ Icc r 1) : HasDerivAt f (f' s) s := by
    have h₁ := disc_deriv (by linarith only [hp.1] : 0 < p) hy (h0.trans_le hs.1)
    simpa only [f, f', L, mul_one] using!
      (h₁.const_mul r).add ((hasDerivAt_id' s).const_mul 1.98)
  have hm : MonotoneOn f (Icc r 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) ?_
    intro s hs
    have hrs := (interior_subset hs).1
    have hs' := h0.trans_le hrs
    have hL : L s ≤ 1.98 := slope_bound hp (by positivity : 0 ≤ y*s^p)
    have h : r*L s ≤ 1.98*s :=
      (mul_le_mul_of_nonneg_left hL h0.le).trans (by linarith only [hrs])
    unfold f'
    field_simp
    linarith only [h]
  have he := hm (left_mem_Icc.mpr hr.2) (right_mem_Icc.mpr hr.2) hr.2
  unfold f at he
  rw [Real.one_rpow, mul_one] at he
  linarith only [he]

private theorem window (hp : p ∈ Icc (7.91633:ℝ) 7.916331) : p ∈ Icc (6:ℝ) 7.92 :=
  ⟨by linarith only [hp.1], by linarith only [hp.2]⟩

theorem refined_small (hp : p ∈ Icc (7.91633:ℝ) 7.916331)
    (hu : u ∈ Icc (0:ℝ) 0.001) (hy : 0 ≤ y) :
    (1-u)*(disc p (y*(1-u)^p)-disc p y) ≤ 2*(1-u)*u := by
  have hr : 1-u ∈ Icc (0:ℝ) 1 := ⟨by linarith only [hu.2], sub_le_self _ hu.1⟩
  refine (refined_linear (window hp) hr hy).trans ?_
  rw [sub_sub_cancel]
  exact mul_le_mul_of_nonneg_right (by linarith only [hu.2]) hu.1

theorem refined_left (hp : p ∈ Icc (7.91633:ℝ) 7.916331)
    (hu : u ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y) :
    (1-u)*(disc p (y*(1-u)^p)-disc p y) ≤ 3*u := by
  have hr : 1-u ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  linarith only [refined_linear (window hp) hr hy, hu.1]

theorem kernel_left (hp : p ∈ Icc (7.91633:ℝ) 7.916331) (hu : u ∈ Icc (0:ℝ) 1) :
    kernel p u ≤ 7*u :=
  (kernel_volume (by linarith only [hp.1] : 1 < p) hu).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hp.2]) hu.1)

theorem kernel_right (hp : p ∈ Icc (7.91633:ℝ) 7.916331) (hu : u ∈ Icc (0:ℝ) 1) :
    kernel p u ≤ 1-u := by
  have hp0 : 0 < p := by linarith only [hp.1]
  have hg : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp0).mpr (by linarith only [hp.1]))
  have hr := sub_nonneg.mpr hu.2
  exact (mul_le_of_le_one_right (mul_nonneg hg hr)
    (sub_le_self _ (Real.rpow_nonneg hr p))).trans
    (mul_le_of_le_one_left hr (sub_le_self _ (by positivity)))

end JointEntropy.Hex
