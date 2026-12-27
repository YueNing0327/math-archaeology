import JointEntropy.RampDefs
import JointEntropy.MidFirstSlope

/-! Old and entering cells when a row grows. At switches of the
negative premium the increasing price argument uses its left derivative. -/
open Set
namespace JointEntropy.Grid.Ramp

variable {r V t a δ ξ : ℝ}

/-- Freeze an entering cell's positive premium at the full width t. -/
theorem new_price (hr : 9 ≤ r) (hV : V ∈ Ioc (0:ℝ) t) (hδ : 0 ≤ δ)
    (ha : a ∈ Ioc (0:ℝ) t) :
    midRowPrice r (Real.log V - δ/V - Real.log a) ≤ t/a + Real.log (V/t) - δ/V := by
  have ht := hV.1.trans_le hV.2
  have h : Real.log V - δ/V - Real.log a ≤ Real.log t - Real.log a :=
    sub_le_sub ((sub_le_self _ (div_nonneg hδ hV.1.le)).trans
      (Real.log_le_log hV.1 hV.2)) le_rfl
  have hp := (positivePrice_mono (by norm_num : (1:ℝ) ≤ 1.377) h).trans
    (positivePrice_le_exp (by norm_num) _)
  rw [Real.exp_sub, Real.exp_log ht, Real.exp_log ha.1] at hp
  rw [midRowPrice, Real.log_div hV.1.ne' ht.ne']
  linarith only [hp, midB_nonneg hr (-(Real.log V - δ/V - Real.log a))]

/-- The expansion of the positive premium costs at most the difference
of reciprocal heights. The factor exp(-ξ) absorbs the extra 1+ξ. -/
private theorem positive_charge (hV : V ∈ Ioc (0:ℝ) t) (hξ : 0 ≤ ξ)
    (ha : a ∈ Ioc (0:ℝ) t) :
    positiveSlope 1.377 (Real.log V - ξ - Real.log a) * ((1+ξ)/V) ≤ 1/a - 1/t := by
  let u := Real.log V - ξ - Real.log a
  have hq : 0 ≤ (1+ξ)/V := div_nonneg (add_nonneg zero_le_one hξ) hV.1.le
  have hz : 1/t ≤ (1+ξ)/V :=
    (one_div_le_one_div_of_le hV.1 hV.2).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hξ) hV.1.le)
  have he : Real.exp u * ((1+ξ)/V) ≤ 1/a := by
    have hexp := Real.exp_pos ξ
    calc
      _ = ((1+ξ)/Real.exp ξ)/a := by
        rw [show u = Real.log V - ξ - Real.log a by rfl, Real.exp_sub, Real.exp_sub,
          Real.exp_log hV.1, Real.exp_log ha.1]
        have hv := hV.1
        have ha' := ha.1
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        ((div_le_one hexp).mpr (by simpa [add_comm] using Real.add_one_le_exp ξ)) ha.1.le
  refine (mul_le_mul_of_nonneg_right (min_le_right (1.377-1)
    (max (Real.exp u - 1) 0)) hq).trans ?_
  rw [max_mul_of_nonneg _ _ hq, zero_mul, sub_mul, one_mul]
  exact max_le (sub_le_sub he hz) (sub_nonneg.mpr (one_div_le_one_div_of_le ha.1 ha.2))

/-- The negative premium is evaluated at a smaller argument than
-log(V/t)+ξ, so the first-layer slope test applies without any switch
regularity assumption. -/
private theorem negative_charge (hr : 9 ≤ r) (hV : V ∈ Ioc (0:ℝ) t)
    (hξ : ξ ∈ Icc 0 (min (Real.log 2) (0.173*(1-V/t)/(V/t))))
    (ha : a ∈ Ioc (0:ℝ) t) :
    let T := -(Real.log V - ξ - Real.log a)
    derivWithin (midB r) (Iio T) T * ((1+ξ)/V) ≤ (V/t - 1 - Real.log (V/t))/V := by
  intro T
  have ht := hV.1.trans_le hV.2
  have hβ : V/t ∈ Ioc (0:ℝ) 1 := ⟨div_pos hV.1 ht, (div_le_one ht).mpr hV.2⟩
  have hT : T ≤ -Real.log (V/t) + ξ := by
    rw [Real.log_div hV.1.ne' ht.ne']
    unfold T
    linarith only [Real.log_le_log ha.1 ha.2]
  have hm := (midB_one_sided hr T).2.2.trans
    (min_le_min le_rfl (mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub hT (le_refl 0.21)) le_rfl) (by norm_num)))
  rw [← mul_div_assoc, mul_comm _ (1+ξ)]
  exact div_le_div_of_nonneg_right (mid_first_slope hβ hξ hm) hV.1.le

private theorem arg_deriv (hV : 0 < V) (δ a : ℝ) :
    HasDerivAt (fun s => Real.log s - δ/s - Real.log a) ((1+δ/V)/V) V := by
  have hdiv := (hasDerivAt_const V δ).div (hasDerivAt_id' V) hV.ne'
  convert ((Real.hasDerivAt_log hV.ne').fun_sub hdiv).sub_const (Real.log a) using 1
  field_simp
  ring

private theorem price_deriv {u : ℝ → ℝ} {q : ℝ} (hr : 9 ≤ r) (hd : HasDerivAt u q V)
    (hm : MapsTo (fun s => -u s) (Ici V) (Iic (-u V))) :
    let m := derivWithin (midB r) (Iio (-u V)) (-u V)
    HasDerivWithinAt (fun s => midRowPrice r (u s))
      (q + positiveSlope 1.377 (u V)*q - m * -q) (Ici V) V := by
  intro m
  have hn : HasDerivWithinAt (fun s => midB r (-u s)) (m * -q) (Ici V) V :=
    HasDerivWithinAt.comp (h₂ := midB r) (h := fun s => -u s) (h₂' := m) V
      (midB_hasLeftDeriv hr (-u V)).Iic_of_Iio hd.fun_neg.hasDerivWithinAt hm
  have hp := (positivePrice_hasDerivAt (by norm_num : (1:ℝ) ≤ 1.377) (u V)).comp V hd
  exact ((hd.const_add 1).fun_add hp).hasDerivWithinAt.fun_sub hn

private theorem arg_maps (hV : 0 < V) (hδ : 0 ≤ δ) (a : ℝ) :
    MapsTo (fun s => -(Real.log s - δ/s - Real.log a)) (Ici V)
      (Iic (-(Real.log V - δ/V - Real.log a))) := by
  intro s hs
  have hVs : V ≤ s := hs
  have h₁ : Real.log V ≤ Real.log s := Real.log_le_log hV hVs
  have h₂ : δ/s ≤ δ/V := div_le_div_of_nonneg_left hδ hV hVs
  exact neg_le_neg (sub_le_sub (sub_le_sub h₁ h₂) le_rfl)

/-- Right tangent of the old cell price. In fact the price itself
has a right derivative with the stated bound. -/
theorem slope_price (hr : 9 ≤ r) (hV : V ∈ Ioc (0:ℝ) t)
    (hδ : δ/V ∈ Icc 0 (min (Real.log 2) (0.173*(1-V/t)/(V/t))))
    (ha : a ∈ Ioc (0:ℝ) t) :
    Jet (fun s => midRowPrice r (Real.log s - δ/s - Real.log a)) V
      ((1 + δ/V + (V/t-1-Real.log (V/t)))/V + (1/a - 1/t)) := by
  let u := fun s : ℝ => Real.log s - δ/s - Real.log a
  let q := (1+δ/V)/V
  let m := derivWithin (midB r) (Iio (-u V)) (-u V)
  have hδ0 : 0 ≤ δ := (mul_nonneg hδ.1 hV.1.le).trans_eq (div_mul_cancel₀ δ hV.1.ne')
  have hd' := price_deriv hr (arg_deriv hV.1 δ a) (arg_maps hV.1 hδ0 a)
  refine ⟨_, _, hd', ?_, rfl, .of_forall (fun _ => le_rfl)⟩
  calc
    _ = q + m*q + positiveSlope 1.377 (u V)*q := by ring
    _ ≤ q + (V/t-1-Real.log (V/t))/V + (1/a - 1/t) :=
      add_le_add (add_le_add le_rfl (negative_charge hr hV hδ ha)) (positive_charge hV hδ.1 ha)
    _ = _ := by rw [add_div]

end JointEntropy.Grid.Ramp
