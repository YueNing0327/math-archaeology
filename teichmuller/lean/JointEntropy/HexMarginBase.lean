import JointEntropy.HexSmallDefs
import JointEntropy.PairMargin

/-! six-small.md §3: match the actual corrected shift by an intermediate
log-ratio. Keep the added label's nonlinear price on both sides of the
comparison, while subtracting the linear part exactly. -/
open Set JointEntropy.Pairing
namespace JointEntropy.Hex

variable {l d a b₁ t ξ : ℝ} {f g₁ j : ℝ → ℝ}

private theorem shift_realized (hl : 0 < l) (h0 : Valid l d) (hb₁ : Step chargePlan b₁)
    (ht : 0 ≤ t) (hv : Valid (l+t) (d+b₁*t)) :
    let Y := Real.log (l+t)-Real.log l
    ∃ y ∈ Icc 0 Y, tag (l+t) (d+b₁*t) - tag l d = shift y (d/l) := by
  intro Y
  have hp := add_pos_of_pos_of_nonneg hl ht
  have hY : 0 ≤ Y := sub_nonneg.mpr (Real.log_le_log hl (le_add_of_nonneg_right ht))
  have hr : Real.exp (-Y) = l/(l+t) := by
    rw [show -Y = Real.log l-Real.log (l+t) by unfold Y; ring, Real.exp_sub,
      Real.exp_log hl, Real.exp_log hp]
  have hleft : shift 0 (d/l) ≤ tag (l+t) (d+b₁*t) - tag l d := by
    have hm : tag l d ≤ tag (l+t) (d+b₁*t) := Comp.axis_mono hl h0 hb₁.comp ht hv
    rw [shift, neg_zero, Real.exp_zero, one_mul]
    linarith only [hm]
  have hright : tag (l+t) (d+b₁*t) - tag l d ≤ shift Y (d/l) := by
    have hb : -0.157 ≤ b₁ := hb₁.1
    have he : l/(l+t)*(0.157+d/l) ≤ 0.157+(d+b₁*t)/(l+t) := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_right hb ht]
    rw [shift, hr]
    unfold tag Comp.tag Y
    linarith only [he]
  have hc : Continuous (fun y => shift y (d/l)) := by unfold shift; fun_prop
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hY hc.continuousOn ⟨hleft, hright⟩
  exact ⟨y, hy, he.symm⟩

private theorem cancel {x y z c m n r G H W : ℝ} (hl : 0 < l) (ht : 0 ≤ t)
    (hy : 0 ≤ y) (hr : 1 ≤ r) (hg : z+x-y ≤ H-G+W)
    (h : x*(m-l) - l/(l+t)*y*(n-l) ≤ l*(z+c)) :
    G+x*(m/l) - (H+y*((n+t*r)/(l+t))) ≤ c + W := by
  have hp := add_pos_of_pos_of_nonneg hl ht
  apply le_of_mul_le_mul_left _ hl
  field_simp at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_left hg (mul_pos hl hp).le,
    mul_nonneg (mul_nonneg (mul_nonneg hl.le ht) hy) (sub_nonneg.mpr hr)]

private theorem price_eq (x : ℝ) : price x = 1+x+sixP sixNegative x := by
  unfold price sixP
  ring

/-- Simultaneous absolute and difference bounds for an added row. -/
theorem margin_bounds (hf : Profile chargePlan l f) (hj : Profile chargePlan 1 j)
    (hl : 0 < l) (h0 : Valid l d) (ha : Step chargePlan a)
    (hb₁ : Step chargePlan b₁) (ht : 0 ≤ t) (hv : Valid (l+t) (d+b₁*t))
    (hFine : Fine l f) (hg' : g₁ = fun x => price (x+ξ)) :
    let u := d/l
    let R := -Real.log l + u - ξ
    ∃ y ∈ Icc 0 (Real.log (l+t)-Real.log l),
      margin l d a f g₁ ≤ 2+0.157+u-R+sixP sixNegative (-R)+(1+0.157+u)*1.0472 ∧
      margin l d a f g₁ - margin (l+t) (d+b₁*t) a (fun z => f z+t*j z) g₁ ≤
        sixD u y (shift y u) + sixP sixNegative (-R) - sixP sixNegative (shift y u-R) := by
  intro u R
  let Y := Real.log (l+t)-Real.log l
  have hp := add_pos_of_pos_of_nonneg hl ht
  have hU : u ∈ Icc (0:ℝ) (Real.log 2) := h0.ratio hl
  obtain ⟨y, hy, hshift⟩ := shift_realized hl h0 hb₁ ht hv
  have ha' : -0.157 ≤ a := ha.1
  have hx : 0 ≤ 1+u-a := by linarith only [hU.1, ha.2, Real.log_two_lt_d9]
  have hX : 0 ≤ 1+(d+b₁*t)/(l+t)-a := by
    linarith only [(hv.ratio hp).1, ha.2, Real.log_two_lt_d9]
  have htag : tag l d + ξ = -R := by unfold tag Comp.tag R u; ring
  have hG : g₁ (tag l d) = 1+ -R+sixP sixNegative (-R) := by
    simp only [hg', htag, price_eq]
  refine ⟨y, hy, ?_, ?_⟩
  · have hd : deriv f (tag l d)/l ≤ 1+1.0472 := (div_le_iff₀ hl).mpr (hf.bounds _).2
    rw [margin, hG]
    change 1+ -R+sixP sixNegative (-R)+(1+u-a)*(deriv f (tag l d)/l) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hd hx, ha']
  · have he : 0.157+a ∈ Icc (0:ℝ) (Real.log 2+0.157) :=
      ⟨by linarith only [ha'], by linarith only [ha.2]⟩
    have hfac : 1+0.157+u+Y-(tag (l+t) (d+b₁*t)-tag l d)-(0.157+a) =
        1+(d+b₁*t)/(l+t)-a := by
      unfold tag Comp.tag u Y
      ring
    change y ∈ Icc 0 Y at hy
    have hcmp := hFine hU hy.1 hy.2 hshift he (hX.trans_eq hfac.symm)
    have hr : Real.exp (-Y) = l/(l+t) := by
      rw [show -Y = Real.log l-Real.log (l+t) by unfold Y; ring, Real.exp_sub,
        Real.exp_log hl, Real.exp_log hp]
    rw [show 1+0.157+u-(0.157+a) = 1+u-a by ring, hfac, hr] at hcmp
    have ht' : tag (l+t) (d+b₁*t) + ξ = shift y u - R := by
      change tag (l+t) (d+b₁*t) - tag l d = shift y u at hshift
      linarith only [hshift, htag]
    have hH : g₁ (tag (l+t) (d+b₁*t)) = 1+(shift y u-R)+sixP sixNegative (shift y u-R) := by
      simp only [hg', ht', price_eq]
    have hjd (x) := ((hf.diff x).fun_add ((hj.diff x).const_mul t)).deriv
    rw [margin, margin, hjd, add_sub_assoc (sixD u y (shift y u))]
    refine cancel hl ht hX (hj.bounds _).1 ?_ hcmp
    rw [hG, hH]
    change tag (l+t) (d+b₁*t) - tag l d = shift y u at hshift
    unfold tag Comp.tag at hshift
    unfold Y
    unfold u at hshift ⊢
    linarith only [hshift]

end JointEntropy.Hex
