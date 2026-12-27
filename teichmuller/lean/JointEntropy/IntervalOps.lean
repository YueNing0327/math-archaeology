import JointEntropy.IntervalFloor

/-! Enclosures for signed arithmetic. Every theorem is conditional only on the
success flag of the *output* interval: it entails all required input checks. -/
namespace JointEntropy.Cert
variable {a b : I} {x y : ℝ}

theorem I.Holds.add (hx : a.Holds x) (hy : b.Holds y) : (a+b).Holds (x+y) := by
  intro h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp (show a.ok && b.ok = true from h)
  change v (a.lo+b.lo) ≤ x+y ∧ x+y ≤ v (a.hi+b.hi)
  have he (m n : ℤ) : v (m+n) = v m + v n := by rw [v,v,v,Int.cast_add,add_div]
  rw [he,he]
  exact ⟨add_le_add (hx ha).1 (hy hb).1, add_le_add (hx ha).2 (hy hb).2⟩

theorem I.Holds.sub (hx : a.Holds x) (hy : b.Holds y) : (a-b).Holds (x-y) := by
  intro h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp (show a.ok && b.ok = true from h)
  change v (a.lo-b.hi) ≤ x-y ∧ x-y ≤ v (a.hi-b.lo)
  have he (m n : ℤ) : v (m-n) = v m - v n := by rw [v,v,v,Int.cast_sub,sub_div]
  rw [he,he]
  exact ⟨sub_le_sub (hx ha).1 (hy hb).2, sub_le_sub (hx ha).2 (hy hb).1⟩

theorem I.Holds.neg (hx : a.Holds x) : (-a).Holds (-x) := by
  intro h
  change v (-a.hi) ≤ -x ∧ -x ≤ v (-a.lo)
  have he (m : ℤ) : v (-m) = -v m := by rw [v,v,Int.cast_neg,neg_div]
  rw [he,he]
  exact ⟨neg_le_neg (hx h).2, neg_le_neg (hx h).1⟩

theorem I.Holds.cap (hx : a.Holds x) (hy : b.Holds y) : (a.cap b).Holds (min x y) := by
  intro h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp (show a.ok && b.ok = true from h)
  change v (min a.lo b.lo) ≤ min x y ∧ min x y ≤ v (min a.hi b.hi)
  rw [v_mono.map_min,v_mono.map_min]
  exact ⟨min_le_min (hx ha).1 (hy hb).1, min_le_min (hx ha).2 (hy hb).2⟩

theorem I.Holds.inv (hx : a.Holds x) : a.inv.Holds x⁻¹ := by
  intro h
  simp only [I.inv, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlo,hhi⟩ := hx h.1
  have hl : 0 < (a.lo:ℝ) := Int.cast_pos.mpr h.2
  have hp : 0 < v a.lo := div_pos hl S_pos
  have hp' := hp.trans_le hlo
  have hu : 0 < a.hi := by
    have hh := hp'.trans_le hhi
    unfold v at hh
    exact Int.cast_pos.mp ((div_pos_iff_of_pos_right S_pos).mp hh)
  have he (m : ℤ) : ((S^2 : ℤ) : ℝ) / m / S = (v m)⁻¹ := by
    rw [v, Int.cast_pow, inv_div, div_right_comm, sq, mul_div_cancel_right₀ _ S_pos.ne']
  change v (S^2/a.hi) ≤ x⁻¹ ∧ x⁻¹ ≤ v (-(-(S^2)/a.lo))
  constructor
  · refine (div_le_div_of_nonneg_right (floor_le (S^2) hu) S_pos.le).trans ?_
    rw [he,inv_eq_one_div,inv_eq_one_div]
    exact one_div_le_one_div_of_le hp' hhi
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_ceil (S^2) h.2) S_pos.le)
    rw [he,inv_eq_one_div,inv_eq_one_div]
    exact one_div_le_one_div_of_le hp hlo

/-- At fixed k either sign is possible, but endpoint bounds always suffice. -/
private theorem from_ends {l z r k L U : ℝ} (hz : l ≤ z ∧ z ≤ r)
    (hl : L ≤ k*l ∧ k*l ≤ U) (hr : L ≤ k*r ∧ k*r ≤ U) : L ≤ k*z ∧ k*z ≤ U := by
  rcases le_total 0 k with hk | hk
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_left hz.1 hk),
      (mul_le_mul_of_nonneg_left hz.2 hk).trans hr.2⟩
  · exact ⟨hr.1.trans (mul_le_mul_of_nonpos_left hz.2 hk),
      (mul_le_mul_of_nonpos_left hz.1 hk).trans hl.2⟩

private theorem rounded_corner {L U j k : ℤ} (hl : L ≤ j*k) (hu : j*k ≤ U) :
    v (L/S) ≤ v j * v k ∧ v j * v k ≤ v (-(-U/S)) := by
  have he : v j * v k = ((j*k : ℤ) : ℝ) / S / S := by
    rw [v,v,Int.cast_mul]
    ring
  rw [he]
  exact ⟨div_le_div_of_nonneg_right
    ((floor_le L scale_pos).trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hl) S_pos.le)) S_pos.le,
    div_le_div_of_nonneg_right
    ((div_le_div_of_nonneg_right (Int.cast_le.mpr hu) S_pos.le).trans (le_ceil U scale_pos)) S_pos.le⟩

theorem I.Holds.mul (hx : a.Holds x) (hy : b.Holds y) : (a*b).Holds (x*y) := by
  intro h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp (show a.ok && b.ok = true from h)
  have h1 : v (a*b).lo ≤ v a.lo * y ∧ v a.lo * y ≤ v (a*b).hi := by
    apply from_ends (hy hb)
    · exact rounded_corner (min_le_of_left_le (min_le_left _ _))
        (le_max_of_le_left (le_max_left _ _))
    · exact rounded_corner (min_le_of_left_le (min_le_right _ _))
        (le_max_of_le_left (le_max_right _ _))
  have h2 : v (a*b).lo ≤ v a.hi * y ∧ v a.hi * y ≤ v (a*b).hi := by
    apply from_ends (hy hb)
    · exact rounded_corner (min_le_of_right_le (min_le_left _ _))
        (le_max_of_le_right (le_max_left _ _))
    · exact rounded_corner (min_le_of_right_le (min_le_right _ _))
        (le_max_of_le_right (le_max_right _ _))
  rw [mul_comm x y]
  rw [mul_comm _ y] at h1 h2
  exact from_ends (hx ha) h1 h2

theorem I.Holds.div (hx : a.Holds x) (hy : b.Holds y) : (a/b).Holds (x/y) := by
  rw [div_eq_mul_inv x y]
  exact hx.mul hy.inv

end JointEntropy.Cert
