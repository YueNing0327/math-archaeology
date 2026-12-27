import JointEntropy.HexBridge

/-! six-large.md §4.2, the unbounded z segment. The finite cutoff is
fixed at η=.48. All powers and logarithms use the actual p and z. -/

namespace JointEntropy.Hex.Tall
variable {p z : ℝ}

/-- Bound the two powers by seventh powers. Their ratio stays under control
even when z tends to infinity. -/
private theorem powers (hp : p ∈ Set.Icc (7.91633:ℝ) 7.916331) (hz : 20 ≤ z) :
    gamma p ∈ Set.Icc (0.87:ℝ) 0.875 ∧
    x 0.48 p z ∈ Set.Ioc (0:ℝ) 0.001 ∧
    0 ≤ tau p z ∧ tau p z ≤ 1/z ∧ 10000*tau p z ≤ x 0.48 p z := by
  have hp0 : 0 < p := by linarith only [hp.1]
  have hz0 : 0 < z := by linarith only [hz]
  have hz1 : 1/z ≤ 1 := (div_le_one hz0).mpr (by linarith only [hz])
  have ht : 0 ≤ (1/z)^p := Real.rpow_nonneg (by positivity) _
  have hx0 : 0 < 0.48*11.70/z := by positivity
  have hx1 : 0.48*11.70/z ≤ 0.30 := (div_le_iff₀ hz0).mpr (by linarith only [hz])
  refine ⟨⟨?_, ?_⟩, ⟨Real.rpow_pos_of_pos hx0 _, ?_⟩, ht, ?_, ?_⟩
  · unfold gamma
    rw [le_sub_comm, div_le_iff₀ hp0]
    linarith only [hp.1]
  · unfold gamma
    rw [sub_le_comm, le_div_iff₀ hp0]
    linarith only [hp.2]
  · calc
      x 0.48 p z ≤ (0.48*11.70/z)^(7:ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx0 (hx1.trans (by norm_num)) (by linarith only [hp.1])
      _ ≤ (0.30:ℝ)^(7:ℝ) := Real.rpow_le_rpow hx0.le hx1 (by norm_num)
      _ ≤ 0.001 := by norm_num
  · exact Real.rpow_le_self_of_le_one (by positivity) hz1 (by linarith only [hp.1])
  · have hbig : (10000:ℝ) ≤ (0.48*11.70:ℝ)^p :=
      le_trans (by norm_num) (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hp.1] : (7:ℝ) ≤ p))
    unfold x tau
    rw [show 0.48*11.70/z = 0.48*11.70*(1/z) by ring, Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right hbig ht

/-- Keep the factor γ in Bernoulli; dropping it would not pay for the
logarithmic endpoint. -/
private theorem factors {γ x τ : ℝ} (hγ : γ ∈ Set.Icc (0.87:ℝ) 0.875)
    (hx : x ∈ Set.Ioc (0:ℝ) 0.001) (ht : 0 ≤ τ) (htx : 10000*τ ≤ x) :
    let X := (1+τ)^γ
    let Y := X/(1+x)^γ
    1 ≤ X ∧ X < 1.001 ∧ 0.998 ≤ Y ∧ Y ≤ 1 ∧
      1 - (0.35*X+0.65*Y) ≤ 0.65*0.875*x*Y := by
  have hγ0 : 0 ≤ γ := by linarith only [hγ.1]
  have hγ1 : γ ≤ 1 := by linarith only [hγ.2]
  have hx0 := hx.1
  have hX : 1 ≤ (1+τ)^γ := Real.one_le_rpow (by linarith only [ht]) hγ0
  have hB : 0 < (1+x)^γ := by positivity
  have hB' : (1+x)^γ ≤ 1+0.875*x :=
    (rpow_one_add_le_one_add_mul_self (by linarith only [hx0]) hγ0 hγ1).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hγ.2 hx0.le) 1)
  have hY : 0.998 ≤ (1+τ)^γ / (1+x)^γ := by
    rw [le_div_iff₀ hB]
    linarith only [hX, hB', hx.2]
  refine ⟨hX, ?_, hY, ?_, ?_⟩
  · refine (Real.rpow_le_self_of_one_le (by linarith only [ht]) hγ1).trans_lt ?_
    linarith only [htx, hx.2]
  · rw [div_le_iff₀ hB, one_mul]
    exact Real.rpow_le_rpow (by positivity) (by linarith only [ht, htx]) hγ0
  · have h := mul_le_mul_of_nonneg_left hB' (show 0 ≤ (1+τ)^γ / (1+x)^γ from
      le_trans (by norm_num) hY)
    rw [div_mul_cancel₀ _ hB.ne'] at h
    linarith only [h, hX]

private theorem full_width {a D x Y τ : ℝ} (ha : 0.94 ≤ a) (hD : 0.998 ≤ D)
    (hx : 0 < x) (hY : 0.998 ≤ Y) (htx : 10000*τ ≤ x)
    (hk : 1-D ≤ 0.65*0.875*x*Y) :
    let s := 0.65*x*Y/0.48 - τ
    0 ≤ s ∧ demand 2.0472 a D ≤ s := by
  have hu : 0 < 1+a := by linarith only [ha]
  have hw : 0 < a+D := by linarith only [ha, hD]
  have hq := div_pos hu hw
  have hq' : (1+a)/(a+D) ≤ 1/0.99 := by
    rw [div_le_iff₀ hw]
    linarith only [ha, hD]
  have hxy := mul_le_mul_of_nonneg_left hY hx.le
  have hxy0 : 0 ≤ 0.65*0.875*x*Y := by linarith only [hxy, hx]
  constructor
  · norm_num at hxy ⊢
    linarith only [hxy, hx, htx]
  calc
    demand 2.0472 a D ≤ 2.0472*(1+a)*((1+a)/(a+D)-1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) (by positivity)
    _ = 2.0472*((1+a)/(a+D))*(1-D) := by field_simp; ring
    _ ≤ 2.0472*((1+a)/(a+D))*(0.65*0.875*x*Y) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ ≤ 2.0472*(1/0.99)*(0.65*0.875*x*Y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' (by norm_num)) hxy0
    _ ≤ 0.65*x*Y/0.48 - τ := by
      norm_num at hxy ⊢
      linarith only [hxy, hx, htx]

private theorem bounds (hp : p ∈ Set.Icc (7.91633:ℝ) 7.916331) (hz : 20 ≤ z) :
    0 ≤ h p z ∧ h p z ≤ 0.058 ∧ T p z ≤ 0.381 ∧ 0.998 ≤ D 0.48 p z ∧
    0 ≤ s 0.48 p z ∧ demand 2.0472 (1-h p z) (D 0.48 p z) ≤ s 0.48 p z := by
  obtain ⟨hγ,hx,ht,ht',htx⟩ := powers hp hz
  obtain ⟨hX,hX',hY,_,hk⟩ := factors hγ hx ht htx
  have hz0 : 0 < z := by linarith only [hz]
  have hg : 0 < gamma p := by linarith only [hγ.1]
  change 1 ≤ X p z at hX
  change X p z < 1.001 at hX'
  change 0.998 ≤ Y 0.48 p z at hY
  have hh : h p z ≤ 0.058 := by
    rw [h, div_le_iff₀ hg]
    refine (sub_le_self _ ht).trans ?_
    rw [div_le_iff₀ hz0]
    linarith only [hX', mul_le_mul hγ.1 hz (by norm_num) hg.le]
  have hD : 0.998 ≤ D 0.48 p z := by
    unfold D
    linarith only [hX,hY]
  refine ⟨div_nonneg (sub_nonneg.mpr (ht'.trans
    (div_le_div_of_nonneg_right hX hz0.le))) hg.le, hh, ?_, hD, ?_⟩
  · rw [T, div_le_iff₀ hz0]
    linarith only [hX', hz]
  · rw [show s 0.48 p z = 0.65*x 0.48 p z*Y 0.48 p z/0.48-tau p z by unfold s Y; ring]
    exact full_width (by linarith only [hh]) hD hx.1 hY htx hk

end JointEntropy.Hex.Tall

namespace JointEntropy.Hex
open Set

/-- Tail parameters for the physical plan, including the b=1 endpoint
and the residual room with the refined (not the old) kernel weight. -/
theorem tail_coeffs {p z : ℝ} (hp : p ∈ Icc (7.91633:ℝ) 7.916331) (hz : 20 ≤ z) :
    let h := midShortH p z
    let D := wideD 0.48 p z
    let s := wideS 0.48 p z
    0 ≤ h ∧ 0.94 ≤ 1-h ∧ 0.87 ≤ 1-2.0472*h ∧ D ∈ Icc 0.998 1 ∧
    0 ≤ s ∧ demand 2.0472 (1-h) D ≤ s ∧ 0.865 ≤ room p z ∧
    0.62 ≤ 0.865-0.623*weight false 0.48 p z := by
  have hp' : 1 < p := by linarith only [hp.1]
  have hz' : 0 < z := by linarith only [hz]
  obtain ⟨hh,hh',hT,hD,hs,hfull⟩ := Tall.bounds hp hz
  obtain ⟨_,heD,hes⟩ := coefficients_eq hp' hz' (by norm_num : (0:ℝ) < 0.48)
  have hD' := wideD_le_one (η := 0.48) (z := z) hp (by linarith only [hz]) (Or.inr (by norm_num))
  rw [heD] at hD'
  dsimp only
  rw [room, (base_eq hp' hz').1, heD, hes, weight_false hp' hz']
  exact ⟨hh, by linarith only [hh'], by linarith only [hh'], ⟨hD,hD'⟩, hs, hfull,
    by linarith only [hh', mul_le_mul_of_nonneg_right rate_window.2 hh],
    by linarith only [hT]⟩

end JointEntropy.Hex
