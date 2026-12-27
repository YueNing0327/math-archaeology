import JointEntropy.RampDefs

/-! Derivative in the physical height at a fixed point of the face.
There is no lower bound on the transverse power, which may vanish. -/

open MeasureTheory Set
namespace JointEntropy.Grid.Ramp

variable {d : ℕ} {p t s : ℝ} {c : Pt d}

theorem root_point_deriv (hp : 1 < p) (hc : 0 ≤ c) (ht : 0 < t) (y : Pt d) :
    HasDerivAt (fun s => rootCost p c s y) (disc p (powerSum p c (fun j => y j/t))) t := by
  have hp0 := zero_lt_one.trans hp
  have ht' := Real.rpow_pos_of_pos ht p
  have hZ := powerSum_nonneg p hc y
  have hnorm : 1 + powerSum p c (fun j => y j/t) = (t^p + powerSum p c y)/t^p := by
    rw [add_div, div_self ht'.ne']
    simp only [powerSum, abs_div, abs_of_pos ht, Real.div_rpow (abs_nonneg _) ht.le,
      Finset.sum_div, mul_div_assoc]
  have hd := (((hasDerivAt_id' t).rpow_const (p := p) (.inl ht.ne')).add_const
    (powerSum p c y)).rpow_const (p := 1/p) (.inl (add_pos_of_pos_of_nonneg ht' hZ).ne')
  rw [disc, hnorm, gamma, neg_sub, Real.div_rpow (by positivity) ht'.le,
    ← Real.rpow_mul ht.le, show p*(1/p-1) = -(p-1) by field_simp; ring,
    Real.rpow_neg ht.le, div_inv_eq_mul]
  convert hd using 1
  · rfl
  · field_simp

theorem root_point_lipschitz (hp : 1 < p) (hc : 0 ≤ c) (ht : 0 < t) (hs : 0 < s)
    (y : Pt d) : |rootCost p c s y - rootCost p c t y| ≤ |s-t| := by
  have hd (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) :=
    (root_point_deriv hp hc (mem_Ioi.mp hu) y).hasDerivWithinAt (s := Ioi 0)
  have hb (u : ℝ) (_ : u ∈ Ioi (0:ℝ)) : ‖disc p (powerSum p c (fun j => y j/u))‖ ≤ 1 := by
    have h1 := le_add_of_nonneg_right (a := (1:ℝ)) (powerSum_nonneg p hc (fun j => y j/u))
    rw [Real.norm_eq_abs, disc, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr (gamma_pos hp).le)
  simpa only [Real.norm_eq_abs, one_mul] using
    (convex_Ioi (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      (mem_Ioi.mpr ht) (mem_Ioi.mpr hs)

end JointEntropy.Grid.Ramp
