import JointEntropy.HexGeoDefs

/-! six-small-geometry §3: each affine option is extended on the whole
y interval, even when its value is negative. No derivative of a maximum
of the three options is taken. -/
noncomputable section
namespace JointEntropy.Hex.Eval
open Real Set

private def heightY (u y : ℝ) := 1 + exp (-y)*(0.157+u)

private def slopeY (a k u y : ℝ) :=
  -1 + exp (-y)*(2*heightY u y-1)*(a-k*shift y u) +
    exp (-y)*heightY u y*(k*heightY u y) + 10.8*y

private def lossY (a k u y : ℝ) :=
  exp (-y)*(4*heightY u y-3)*(a-k*shift y u) +
    2*(exp (-y)*(2*heightY u y-1))*(k*heightY u y) +
    exp (-y)*heightY u y*(k*(heightY u y-1))

private theorem heightY_deriv (u y : ℝ) :
    HasDerivAt (heightY u) (1-heightY u y) y := by
  convert (((hasDerivAt_id' y).neg.exp.mul_const (0.157+u)).const_add 1) using 1
  · rfl
  simp only [heightY, Pi.neg_apply]
  ring

private theorem shiftY_deriv (u y : ℝ) :
    HasDerivAt (fun t ↦ shift t u) (heightY u y) y := by
  convert (((hasDerivAt_id' y).add_const (1+0.157+u)).sub (heightY_deriv u y)) using 1
  · rfl
  ring

private theorem facetY_deriv (a k u y : ℝ) :
    HasDerivAt (fun t ↦ facet a k u t + 10.8*t^2/2) (slopeY a k u y) y := by
  have ht := hasDerivAt_id' y
  have hw := ht.neg.exp.mul (heightY_deriv u y)
  have hv := ((shiftY_deriv u y).const_mul k).const_sub a
  convert ((ht.const_sub ((1+0.157+u)*M)).sub (hw.mul hv)).add
    (((ht.pow 2).const_mul 10.8).div_const 2) using 1
  · rfl
  simp only [slopeY, Pi.neg_apply, Pi.mul_apply, Nat.cast_ofNat]
  ring

private theorem slopeY_deriv (a k u y : ℝ) :
    HasDerivAt (slopeY a k u) (10.8-lossY a k u y) y := by
  have ht := hasDerivAt_id' y
  have hv := heightY_deriv u y
  have hw := ht.neg.exp.mul ((hv.const_mul 2).sub_const 1)
  have ha := ((shiftY_deriv u y).const_mul k).const_sub a
  have hb := (ht.neg.exp.mul hv).mul (hv.const_mul k)
  convert (((hw.mul ha).const_add (-1)).add hb).add (ht.const_mul 10.8) using 1
  · rfl
  simp only [lossY, Pi.neg_apply, Pi.mul_apply]
  ring

private theorem lossY_bound {a k u y : ℝ} (hf : Face a k)
    (hu : u ∈ Icc (0:ℝ) 0.6932) (hy : 0 ≤ y) :
    lossY a k u y ≤ 10.8 := by
  have hface : a ≤ 1.0472 ∧ k ∈ Icc (0:ℝ) 0.52 := by
    rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [M]
  have hk := hface.2.1
  have hk' := hface.2.2
  have he := (exp_pos (-y)).le
  have he' : exp (-y) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  have haux : exp (-y)*(0.157+u) ≤ 0.157+u :=
    mul_le_of_le_one_left (by linarith only [hu.1]) he'
  have ht : 0 ≤ shift y u := by unfold shift; linarith only [hy, haux]
  have hH : 1 ≤ heightY u y := by
    unfold heightY
    exact le_add_of_nonneg_right (mul_nonneg he (by linarith only [hu.1]))
  have hH0 := zero_le_one.trans hH
  have hH' : heightY u y ≤ 1.851 := by unfold heightY; linarith only [haux, hu.2]
  have h₁ : exp (-y)*(4*heightY u y-3)*(a-k*shift y u) ≤
      1*(4*1.851-3)*1.0472 := by
    have hb : 0 ≤ 4*heightY u y-3 := by linarith only [hH]
    have hc := (sub_le_self a (mul_nonneg hk ht)).trans hface.1
    exact (mul_le_mul_of_nonneg_left hc (mul_nonneg he hb)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul he' (by linarith only [hH']) hb zero_le_one)
        (by norm_num))
  have h₂ : 2*(exp (-y)*(2*heightY u y-1))*(k*heightY u y) ≤
      2*(1*(2*1.851-1))*(0.52*1.851) := by
    have hb : 0 ≤ 2*heightY u y-1 := by linarith only [hH]
    gcongr
  have h₃ : exp (-y)*heightY u y*(k*(heightY u y-1)) ≤
      1*1.851*(0.52*(1.851-1)) := by
    have hb := sub_nonneg.mpr hH
    gcongr
  unfold lossY
  linarith only [h₁, h₂, h₃]

theorem convex_facet_y {a k u l r : ℝ} (hf : Face a k)
    (hu : u ∈ Icc (0:ℝ) 0.6932) (hl : 0 ≤ l) :
    ConvexOn ℝ (Icc l r) (fun y => facet a k u y + 10.8*y^2/2) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (fun y _ => (facetY_deriv a k u y).continuousAt.continuousWithinAt)
    (fun y _ => (facetY_deriv a k u y).hasDerivWithinAt)
    (fun y _ => (slopeY_deriv a k u y).hasDerivWithinAt)
  intro y hy
  exact sub_nonneg.mpr (lossY_bound hf hu (hl.trans (interior_subset hy).1))

end JointEntropy.Hex.Eval
end
